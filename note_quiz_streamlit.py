# -*- coding: utf-8 -*-
"""
筆記視窗程式（雲端版：可部署成 Streamlit 網站，預設使用 Claude／OpenAI）

流程：匯入資料(txt/pdf/圖片OCR/錄音轉文字/網頁爬蟲) → 依標題切成區塊並保留來源位置（頁碼＋章節）
      → 生成筆記（有 Ollama：全文大綱 → 分節整理 → 全文總覽；沒有：離線摘要）
      → 由筆記出選擇題／非選題 → 作答並標記信心程度 → 依結果更新筆記的學習狀態（動態筆記）
      → 筆記可匯出成 Markdown／HTML（含表格排版）
"""
import base64
import calendar as pycal
import glob
import hashlib
import hmac
import html as html_lib
import io
import ipaddress
import json
import os
import random
import re
import secrets as pysecrets
import shutil
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import urllib.error
import urllib.request
import uuid
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import date, datetime, timedelta
from html.parser import HTMLParser
from urllib.parse import quote, unquote, urlencode, urlparse
from zoneinfo import ZoneInfo

import streamlit as st
import streamlit.components.v1 as components


try:
    from PIL import Image, UnidentifiedImageError
except ImportError:
    Image = None

    class UnidentifiedImageError(Exception):
        pass
try:
    from PIL import ImageOps
except ImportError:
    ImageOps = None
try:
    import pytesseract
except ImportError:
    pytesseract = None
try:
    import pymupdf as fitz
except ImportError:
    try:
        import fitz
    except ImportError:
        fitz = None
try:
    from pypdf import PdfReader
except ImportError:
    PdfReader = None
try:
    import jieba
    jieba.setLogLevel(60)
except ImportError:
    jieba = None

MAX_FILE = 30 * 1024 * 1024
MAX_DOWNLOAD = 5 * 1024 * 1024
CHUNK_SIZE = 600
STATUS_COLORS = {"需加強": "#c62828", "待確認": "#e65100", "已掌握": "#2e7d32", "未練習": "#757575"}
STATUS_ORDER = ["需加強", "待確認", "未練習", "已掌握"]
STATUS_DOT = {"需加強": "🔴", "待確認": "🟡", "已掌握": "🟢", "未練習": "⚪"}   # 紅／黃／綠／灰


def dot(status):
    return STATUS_DOT.get(status, "⚪")

CONF_TEXT = ["有把握", "略不確定", "非常不確定"]
QUIZ_TYPES = ["選擇題", "非選題", "混合出題"]

STOP_CH = set("的了是在和與及或也都就而為有不我你他這那以於之其並對將可能會要個中")
EN_STOP = {"the", "and", "for", "are", "with", "that", "this", "from", "was", "were", "have",
           "has", "can", "will", "not", "but", "you", "your", "its", "their", "which", "when"}

SCHEMA = """
CREATE TABLE IF NOT EXISTS courses(course_id INTEGER PRIMARY KEY, course_name TEXT UNIQUE NOT NULL, created_at TEXT);
CREATE TABLE IF NOT EXISTS sources(source_id INTEGER PRIMARY KEY, name TEXT, kind TEXT, added TEXT, course_id INTEGER);
CREATE TABLE IF NOT EXISTS chunks(chunk_id INTEGER PRIMARY KEY, source_id INTEGER, text TEXT, location TEXT);
CREATE TABLE IF NOT EXISTS notes(note_id INTEGER PRIMARY KEY, chunk_id INTEGER, heading TEXT,
                                 content TEXT, status TEXT DEFAULT '未練習', course_id INTEGER);
CREATE TABLE IF NOT EXISTS questions(question_id INTEGER PRIMARY KEY, note_id INTEGER, prompt TEXT,
                                     options TEXT, answer TEXT, explanation TEXT, course_id INTEGER);
CREATE TABLE IF NOT EXISTS attempts(attempt_id INTEGER PRIMARY KEY, question_id INTEGER, user_answer TEXT,
                                    correct INTEGER, confidence INTEGER, ts TEXT);
CREATE TABLE IF NOT EXISTS note_source_links(
    link_id INTEGER PRIMARY KEY, note_id INTEGER NOT NULL, chunk_id INTEGER NOT NULL,
    source_role TEXT DEFAULT 'support', created_at TEXT,
    UNIQUE(note_id, chunk_id));
CREATE INDEX IF NOT EXISTS idx_note_source_links_note ON note_source_links(note_id);
CREATE INDEX IF NOT EXISTS idx_note_source_links_chunk ON note_source_links(chunk_id);
CREATE TABLE IF NOT EXISTS review_schedule(
    note_id INTEGER PRIMARY KEY, due_at TEXT, interval_days REAL DEFAULT 0,
    repetitions INTEGER DEFAULT 0, ease_factor REAL DEFAULT 2.5, last_review TEXT);
CREATE TABLE IF NOT EXISTS wrong_answers(
    wrong_id INTEGER PRIMARY KEY, attempt_id INTEGER, question_id INTEGER, note_id INTEGER,
    user_answer TEXT, correct_answer TEXT, explanation TEXT, created_at TEXT);
CREATE TABLE IF NOT EXISTS translations(
    tkey TEXT PRIMARY KEY, target TEXT, text TEXT, created_at TEXT);
CREATE TABLE IF NOT EXISTS source_raw(source_id INTEGER PRIMARY KEY, raw_text TEXT);
CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value TEXT);
CREATE TABLE IF NOT EXISTS events(event_id INTEGER PRIMARY KEY, title TEXT NOT NULL, start_at TEXT NOT NULL, end_at TEXT,
    all_day INTEGER DEFAULT 1, location TEXT DEFAULT '', description TEXT DEFAULT '', kind TEXT DEFAULT '事件',
    course_id INTEGER, source TEXT DEFAULT '手動', ukey TEXT UNIQUE, created_at TEXT, color TEXT DEFAULT '');
"""


# ====================================================================== 文字處理
def is_cjk(s):
    return any("\u4e00" <= c <= "\u9fff" for c in s)


def split_sentences(text):
    parts = re.split(r"(?<=[。！？!?；;])|(?<=\w\.)\s+|\n+", text)
    return [p.strip() for p in parts if p and len(p.strip()) >= 4]


def extract_terms(text):
    out = []
    for w in re.findall(r"[A-Za-z][A-Za-z0-9_\-]{2,}", text):
        if w.lower() not in EN_STOP:
            out.append(w.lower())
    for run in re.findall(r"[\u4e00-\u9fff]+", text):
        if jieba is not None:
            cands = [t for t in jieba.lcut(run) if len(t) >= 2]
        else:
            cands = [run[i:i + n] for n in (2, 3, 4) for i in range(len(run) - n + 1)]
        out += [t for t in cands if t[0] not in STOP_CH and t[-1] not in STOP_CH]
    return out


def term_freq(texts):
    freq = Counter()
    for t in texts:
        freq.update(extract_terms(t))
    return freq


# 常用字（繁／簡）
COMMON_CJK = set(
    "的一是不了人我在有他這中大來上國個到說們為子和你地出道也時年得就那要下以生會自著去之過家學對可她裡後小麼心多天而能好都然沒日於起還發成事只作當想看文無開手十用主行方又如前所本見經頭面公同三已老從動兩長知民樣現分將外但身些與高意進把法此實回二理美點月明爾問力盡第條規定罪者應該並或及其別責任失故因果關係構成要件違刑訴訟權利義務效契約請求損害賠償主張證據判決院檢察官被告原處罰期間自由財產侵護目則例適準依照據情形況如必須得能包括含另外首先次最謂稱分屬關至從而進使造導致產存設立解除終止消滅取喪變內容式程序階段結影響條作功系統資料處析計算數訊網路設方問題答案重概念定義說明解釋範圍標基要般特相同間前後其中此外上以內而言來看認表示指提選擇採執行完開始束繼續持增加減少降低小少高低短新舊"
    "这个们为会时对发学国说过还种经现点问题与进实动机关于从来看没样当么应该开长无两体门东书见车头")
OCR_LANG = "chi_tra+eng"
OCR_WORD_MIN_CONF = 50        # 單一個字詞的信心度
OCR_MIN_KEEP_RATIO = 0.5      # 留下來的字詞要佔全部的一半以上
OCR_PAGE_MIN_CONF = 60        # 留下來的字詞平均信心度
OCR_MIN_CHARS = 8
OCR_MAX_SIDE = 3500           # 掃描頁轉成圖片的最長邊
HANDWRITING_HINT = ("手寫筆記請勾選「用 AI 視覺辨識」，並在側邊欄「AI 設定」填入 Claude 或 OpenAI 金鑰；"
                    "沒有 AI 時，Tesseract 只能可靠辨識印刷文字。")


def text_quality(text):
    """判斷擷取或 OCR 出來的文字是不是亂碼。回傳 (是否亂碼, 原因)，原因是給使用者看的中文說明。
    檢查：太短、無法顯示的字元、編碼錯誤的符號、非文字符號比例、字詞不通順（常用字比例）、
    英文單字沒有母音、每行只有一兩個字。"""
    t = re.sub(r"\s+", "", text or "")
    n = len(t)
    if n < 5:
        return True, "沒有辨識到足夠的文字"
    odd = len(re.findall(r"[\ue000-\uf8ff\ufffd\x00-\x08\x0b\x0c\x0e-\x1f]", t))
    if odd >= 3 or odd / n > 0.03:
        return True, "含有無法顯示的字元（常見於 PDF 字型編碼錯誤）"
    if len(re.findall(r"[\u0080-\u009f]", t)) / n > 0.15:
        return True, "出現大量亂碼符號（疑似編碼錯誤）"

    def is_text(ch):
        if "\u4e00" <= ch <= "\u9fff" or ch.isascii() and ch.isalnum() or "\uff00" <= ch <= "\uffef":
            return True
        cat = unicodedata.category(ch)
        return cat[0] in ("L", "M", "P", "N") or cat == "Sm" or "\u3000" <= ch <= "\u303f"

    if sum(is_text(c) for c in t) / n < 0.70:
        return True, "含有大量不屬於文字的符號"
    cjk = re.findall(r"[\u4e00-\u9fff]", t)
    if len(cjk) >= 20 and sum(c in COMMON_CJK for c in cjk) / len(cjk) < 0.28:
        return True, "字詞不通順（疑似辨識錯誤）"
    words = re.findall(r"[A-Za-z]{3,}", text or "")
    if len(words) >= 8 and sum(1 for w in words if not re.search(r"[aeiouyAEIOUY]", w) and not w.isupper()) / len(words) > 0.4:
        return True, "英文單字不像正常單字（疑似辨識錯誤）"
    lines = [re.sub(r"\s+", "", ln) for ln in (text or "").splitlines() if ln.strip()]
    if len(lines) >= 8 and sum(1 for ln in lines if len(ln) <= 2) / len(lines) > 0.6:
        return True, "辨識結果很破碎（多數行只有一兩個字）"
    return False, ""


def looks_like_garbled(text):
    return text_quality(text)[0]


def clean_ocr_text(text):
    """整理 Tesseract 的輸出：中文字之間被塞進去的空白拿掉，只剩符號的行丟掉"""
    t = re.sub(r"(?<=[\u4e00-\u9fff\u3000-\u303f\uff00-\uffef])[ \t]+(?=[\u4e00-\u9fff\u3000-\u303f\uff00-\uffef])", "", text or "")
    keep = []
    for ln in t.splitlines():
        s = ln.strip()
        if not s or not re.search(r"[\u4e00-\u9fffA-Za-z0-9]", s):
            continue
        keep.append(re.sub(r"[ \t]{2,}", " ", s))
    return "\n".join(keep)


def preprocess_for_ocr(im):
    """灰階 + 自動對比；太小的圖放大（Tesseract 在字高約 30 像素時最準），太大的縮小"""
    g = ImageOps.autocontrast(ImageOps.grayscale(im), cutoff=1) if ImageOps is not None else im.convert("L")
    longest = max(g.size)
    if longest < 1800:
        k = 2400 / longest
        g = g.resize((int(g.width * k), int(g.height * k)), Image.LANCZOS)
    elif longest > 4000:
        g.thumbnail((4000, 4000))
    return g


def _ocr_words(data, min_conf):
    """把 image_to_data 的結果依「區塊／段落／行」組回文字，只保留信心度夠高的字詞"""
    lines, all_conf, kept_conf = {}, [], []
    for i, raw in enumerate(data.get("text", [])):
        txt = (raw or "").strip()
        try:
            conf = float(data["conf"][i])
        except (ValueError, KeyError, IndexError):
            continue
        if not txt or conf < 0:
            continue
        all_conf.append(conf)
        if conf < min_conf:
            continue
        kept_conf.append(conf)
        lines.setdefault((data["block_num"][i], data["par_num"][i], data["line_num"][i]), []).append(txt)
    return "\n".join(" ".join(ws) for _, ws in sorted(lines.items())), all_conf, kept_conf


def ocr_image_checked(im, lang=OCR_LANG):
    """用 Tesseract 辨識一張圖，並把關品質。回傳 (文字, 原因)：
    文字是空字串，代表這張圖無法可靠辨識（多半是手寫字或畫質太差），原因會說明為什麼。
    這樣就不會把亂碼寫進筆記。"""
    if pytesseract is None or Image is None:
        raise ValueError("圖片／掃描頁的 OCR 需要 pillow、pytesseract 與 Tesseract-OCR。\n" + HANDWRITING_HINT)
    gray = preprocess_for_ocr(im)
    try:
        data = pytesseract.image_to_data(gray, lang=lang, config="--oem 1 --psm 3",
                                         output_type=pytesseract.Output.DICT, timeout=45)
    except pytesseract.TesseractError as e:
        raise ValueError("Tesseract 缺少繁體中文語言包（chi_tra），請重新安裝並勾選 Chinese - Traditional。\n"
                         + HANDWRITING_HINT) from e
    raw, all_conf, kept_conf = _ocr_words(data, OCR_WORD_MIN_CONF)
    if not all_conf:
        return "", "沒有辨識到任何文字"
    text = clean_ocr_text(raw)
    if len(re.sub(r"\s+", "", text)) < OCR_MIN_CHARS:
        return "", "可信的文字太少"
    ratio, mean = len(kept_conf) / len(all_conf), sum(kept_conf) / len(kept_conf)
    if ratio < OCR_MIN_KEEP_RATIO or mean < OCR_PAGE_MIN_CONF:
        return "", f"辨識信心度太低（保留 {ratio:.0%}、平均 {mean:.0f}），多半是手寫字或畫質不佳"
    bad, why = pdf_layer_bad(text), "文字含明顯編碼異常"
    if bad:
        return "", why
    return text, ""


def fmt_pages(pages):
    """[3,4,5,9] → 『第 3–5、9 頁』"""
    pages, parts, i = sorted(pages), [], 0
    while i < len(pages):
        j = i
        while j + 1 < len(pages) and pages[j + 1] == pages[j] + 1:
            j += 1
        parts.append(str(pages[i]) if i == j else f"{pages[i]}–{pages[j]}")
        i = j + 1
    return "第 " + "、".join(parts) + " 頁"



# ====================================================================== 結構化切塊（依標題）
HEAD_L1 = re.compile(r"^(?:[壹貳參肆伍陸柒捌玖拾]+[、．.]|第[一二三四五六七八九十百0-9]+[章編篇])")
HEAD_L2 = re.compile(r"^(?:[一二三四五六七八九十]+[、．.]|第[一二三四五六七八九十百0-9]+節)")
HEAD_L3 = re.compile(r"^(?:\d{1,2}[、．.)]|[（(][一二三四五六七八九十0-9]+[）)])")
HEAD_MD = re.compile(r"^(#{1,6})\s+(\S.*)$")

# 內建英文文獻／論文標題規則（層級 1～3）
HEAD_EN_L1 = re.compile(
    r"^(?:(?:Section|Chapter|Part|Article)\s+[IVX0-9A-Z]+[.:]?\s+\S.*|"
    r"(?:\d{1,2}[.)]\s+|[IVX]{1,6}[.)]\s+)[A-Z][^.!?]{1,90}|"
    r"(?:Abstract|Introduction|Background|Literature Review|Related Work|"
    r"Method(?:s|ology)?|Materials and Methods|Experimental Setup|"
    r"Results?|Findings|Discussion|Analysis|Implications|Limitations|"
    r"Conclusion(?:s)?|Summary|Future Work|References|Bibliography|Appendix(?:\s+[A-Z0-9]+)?))$",
    re.I
)
HEAD_EN_L2 = re.compile(r"^(?:\d{1,2}\.\d{1,2}[.)]?\s+|[A-Z][.)]\s+)[A-Za-z][^.!?]{1,90}$")
HEAD_EN_L3 = re.compile(r"^(?:\d{1,2}\.\d{1,2}\.\d{1,2}[.)]?\s+|\([a-z0-9]{1,3}\)\s+)[A-Za-z][^.!?]{1,90}$")

HEAD_MAX_ZH = 30


def head_text_ok(t):
    """像標題的文字才當標題：不含句號等句中標點、不太長、不是純數字"""
    t = (t or "").strip()
    if len(t) < 2 or re.fullmatch(r"[\d\W_]+", t):
        return False
    if any(c in t for c in "。！？!?；;，,→"):
        return False
    core = re.sub(r"[（(][^）)]*[）)]", "", t)
    return len(core) <= (HEAD_MAX_ZH if is_cjk(core) else HEAD_MAX_EN)

HEAD_MAX_EN = 90
PATH_SEP = " › "
LOC_SEP = "｜"
OVERVIEW_TAG = "【總覽】"


def heading_level(line):
    """自動判斷中英文標題層級（1~3），英文上限 90 字元、中文上限 30 字元。"""
    s = line.strip()
    if not s:
        return 0, ""
    m = HEAD_MD.match(s)
    if m:
        return min(len(m.group(1)), 3), m.group(2).strip()[:50]
    if s[-1] in "。！？!?；;，," or "。" in s or "→" in s or len(s) > 100:
        return 0, ""
    core = re.sub(r"[（(][^）)]*[）)]", "", s)
    max_len = HEAD_MAX_ZH if is_cjk(core) else HEAD_MAX_EN
    if len(core) > max_len or ("，" in core and len(core) > 24):
        return 0, ""

    if HEAD_EN_L3.match(s):
        return 3, s[:60]
    if HEAD_EN_L2.match(s):
        return 2, s[:60]
    if HEAD_EN_L1.match(s):
        return 1, s[:60]

    for lv, rx in ((1, HEAD_L1), (2, HEAD_L2), (3, HEAD_L3)):
        if rx.match(s):
            return lv, s
    return 0, ""


def noise_lines(blocks):
    cnt = Counter()
    for text, _ in blocks:
        cnt.update({x.strip() for x in text.splitlines() if x.strip()})
    need = max(3, int(len(blocks) * 0.6))
    return {l for l, c in cnt.items() if c >= need and len(l) <= 40}


def split_sections(blocks):
    stack, out = [], []
    cur = {"lines": [], "loc": None, "path": ""}
    noise = noise_lines(blocks)

    def flush():
        if "".join(cur["lines"]).strip():
            out.append((cur["path"], "\n".join(cur["lines"]), cur["loc"]))
        cur["lines"], cur["loc"] = [], None

    for text, loc in blocks:
        for line in text.splitlines():
            if line.strip() in noise or re.fullmatch(r"\s*\d{1,4}\s*", line):
                continue
            lv, title = heading_level(line)
            if lv:
                flush()
                stack[:] = [x for x in stack if x[0] < lv]
                stack.append((lv, title[:50]))
                cur["path"] = PATH_SEP.join(t for _, t in stack)
            elif line.strip():
                if cur["loc"] is None:
                    cur["loc"] = loc
                cur["lines"].append(line.strip())
        flush()
    return out


def make_chunks(blocks, size=CHUNK_SIZE):
    merged = []
    for path, text, loc in split_sections(blocks):
        if merged:
            p = merged[-1]
            if (p[0] == path or len(p[1]) < 40) and len(p[1]) + len(text) <= size * 1.3:
                p[0], p[1], p[3] = path, p[1] + "\n" + text, loc
                continue
        merged.append([path, text, loc, loc])
    chunks = []
    for path, text, loc1, loc2 in merged:
        loc = loc1 if loc1 == loc2 else f"{loc1}～{loc2}"
        parts, group, length = [], [], 0
        for s in split_sentences(text):
            group.append(s)
            length += len(s)
            if length >= size:
                parts.append(group)
                group, length = [], 0
        if group:
            parts.append(group)
        if len(parts) > 1 and sum(len(x) for x in parts[-1]) < size // 3:
            parts[-2].extend(parts.pop())
        for k, g in enumerate(parts, 1):
            joined = ("" if is_cjk("".join(g)) else " ").join(g).strip()
            if len(joined) < (10 if path else 20):
                continue
            where = loc if len(parts) == 1 else f"{loc}（第{k}段）"
            chunks.append((joined, where + (LOC_SEP + path if path else "")))
    return chunks


def section_of(location, depth=1):
    if LOC_SEP not in location:
        return ""
    return PATH_SEP.join(location.split(LOC_SEP, 1)[1].split(PATH_SEP)[:depth])


def build_outline(locations, limit=60):
    seen, lines = set(), []
    for loc in locations:
        if LOC_SEP not in loc:
            continue
        parts = loc.split(LOC_SEP, 1)[1].split(PATH_SEP)
        for d in range(1, len(parts) + 1):
            key = tuple(parts[:d])
            if key not in seen:
                seen.add(key)
                lines.append("  " * (d - 1) + parts[d - 1])
    if len(lines) > limit:
        lines = lines[:limit] + ["…"]
    return "\n".join(lines)


def strip_md(text):
    out = []
    for line in text.splitlines():
        s = line.strip()
        if not s or s.startswith(("|", ">")):
            continue
        s = re.sub(r"^#{1,6}\s*", "", s)
        s = re.sub(r"^[-*•]\s+", "", s)
        s = re.sub(r"^\d+[.)]\s+", "", s)
        s = s.replace("**", "").replace("`", "").strip()
        if not s or s.startswith("關鍵詞"):
            continue
        out.append(s)
    return "\n".join(out)


def summarize(text, freq, title=None):
    sents = split_sentences(text)
    if not sents:
        return None
    scored = []
    for i, s in enumerate(sents):
        sc = sum(freq[t] for t in set(extract_terms(s))) / (len(s) ** 0.5 + 1)
        scored.append((sc, i))
    k = 3 if len(text) >= 400 else 2
    top = sorted(sorted(scored, reverse=True)[:k], key=lambda x: x[1])
    picked = [sents[i] for _, i in top]
    ranked = sorted(set(extract_terms(text)), key=lambda t: (-freq[t] * len(t), -len(t), t))
    keys = []
    for t in ranked:
        if any(t in x or x in t for x in keys):
            continue
        keys.append(t)
        if len(keys) >= 5:
            break
    content = "\n".join("- " + s for s in picked)
    if keys:
        content += "\n\n**關鍵詞**：" + "、".join(keys)
    heading = (title or (keys[0] if keys else sents[0][:12]))[:30]
    return heading, content


OLLAMA_URL = os.environ.get("OLLAMA_URL", "http://localhost:11434")


def ollama_request(path, payload=None, timeout=300):
    data = json.dumps(payload, ensure_ascii=False).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(OLLAMA_URL + path, data=data, headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        try:
            detail = json.loads(e.read().decode("utf-8")).get("error", "")
        except Exception:
            detail = ""
        if "memory" in detail.lower():
            raise RuntimeError("電腦的記憶體不足，載不起這個模型。請改用較小的模型，例如 qwen3-vl:2b"
                               "（先執行 ollama pull qwen3-vl:2b），並關閉其他佔用記憶體的程式。\n"
                               f"（原始訊息：{detail}）") from e
        if e.code == 404:
            raise RuntimeError("Ollama 找不到這個模型。請在命令列執行：ollama pull 模型名稱，"
                               "或按「測試 Ollama」查看已安裝的模型。" + (f"\n（{detail}）" if detail else "")) from e
        raise RuntimeError(f"Ollama 回應錯誤（HTTP {e.code}）：{detail or e.reason}") from e
    except urllib.error.URLError as e:
        raise RuntimeError("連不上 Ollama（http://localhost:11434）。請確認 Ollama 已經啟動"
                           "（工作列有羊駝圖示，或在命令列執行 ollama serve）。") from e
    except (socket.timeout, TimeoutError) as e:
        raise RuntimeError("Ollama 回應逾時。模型第一次載入或電腦效能較慢時可能發生，"
                           "請稍後再試，或改用較小的模型。") from e
    except json.JSONDecodeError as e:
        raise RuntimeError("Ollama 回傳的資料格式不正確。") from e


def ollama_models():
    data = ollama_request("/api/tags", timeout=5)
    return [m.get("name", "") for m in data.get("models", []) if m.get("name")]


def model_installed(model, installed):
    names = {n if ":" in n else n + ":latest" for n in installed}
    return (model if ":" in model else model + ":latest") in names


def _clean_reply(reply):
    reply = re.sub(r"<think>.*?</think>", "", reply or "", flags=re.S).strip()
    reply = re.sub(r"^```(?:markdown|md)?\s*\n", "", reply)
    reply = re.sub(r"\n```\s*$", "", reply)
    return reply.strip()


def ollama_generate(prompt, model, timeout=600):
    data = ollama_request("/api/generate", {"model": model, "prompt": prompt, "stream": False,
                                            "options": {"temperature": 0.2, "num_ctx": 8192}}, timeout=timeout)
    if data.get("error"):
        raise RuntimeError(f"Ollama 回報錯誤：{data['error']}")
    return _clean_reply(data.get("response"))


def style_block(rules, example, rules_title, example_title):
    parts = []
    if (rules or "").strip():
        parts.append(f"【{rules_title}】\n{rules.strip()[:1500]}")
    if (example or "").strip():
        parts.append(f"【{example_title}】\n{example.strip()[:3000]}")
    return ("\n\n".join(parts) + "\n\n") if parts else ""


ABSTRACT_RE = re.compile(r"^\W*(abstract|摘要|內容摘要|提要)\W*$", re.I)
REFS_RE = re.compile(r"^\W*(references?|bibliography|works cited|參考文獻|參考資料|參考書目|引用文獻)\W*$", re.I)


FOOT_RE = re.compile(r"^\W*(footnotes?|endnotes?|註腳|腳註|頁下註|尾註|註釋)\W*$", re.I)
ACK_RE = re.compile(r"^\W*(acknowledge?ments?|致謝|謝辭|誌謝|致謝辭)\W*$", re.I)
TOC_RE = re.compile(r"^\W*(table of contents|contents|目錄|目次)\W*$", re.I)


def skip_block(style):
    rules = []
    if (style or {}).get("skip_foot"):
        rules.append("不要整理「註腳／腳註／尾註」（頁面下方或文末的註解文字）。")
    if (style or {}).get("skip_ack"):
        rules.append("不要整理「致謝／謝辭」的內容。")
    if (style or {}).get("skip_toc"):
        rules.append("不要整理「目錄」（章節標題與頁碼的列表）。")
    if (style or {}).get("skip_abs"):
        rules.append("不要整理「摘要／Abstract」的內容（只整理正文）。")
    if (style or {}).get("skip_refs"):
        rules.append("不要整理「參考資料／參考文獻／References」的內容，也不要列出文獻清單。")
    for t in (style or {}).get("skip_custom", []):
        rules.append(f"不要整理：{t}")
    return ("【使用者的排除規則】\n" + "\n".join(rules) + "\n\n") if rules else ""


def is_skipped_chunk(loc, content, skip_abs, skip_refs, skip_foot=False, skip_ack=False, skip_toc=False):
    """依章節標題或區塊開頭，判斷這一塊是不是摘要／參考文獻（是的話就不生成筆記）"""
    parts = [p.strip() for p in (loc.split(LOC_SEP, 1)[1].split(PATH_SEP) if LOC_SEP in loc else [])]
    first_line = (content or "").strip().splitlines()[0][:40] if (content or "").strip() else ""
    for cand in parts + [first_line]:
        if skip_abs and ABSTRACT_RE.match(cand):
            return True
        if skip_refs and REFS_RE.match(cand):
            return True
        if skip_foot and FOOT_RE.match(cand):
            return True
        if skip_ack and ACK_RE.match(cand):
            return True
        if skip_toc and TOC_RE.match(cand):
            return True
    return False


def ai_note(text, doc="", path="", outline="", style=None, translate=True):
    style = style or {}
    prompt = (
        "你是大學生的複習筆記助手。請把「這一段原文」整理成結構化的複習筆記"
        + ("，使用繁體中文。\n"
           "若原文是英文，仍以繁體中文整理，專有名詞第一次出現時在中文後面用括號附英文原文（例如「梯度下降（gradient descent）」）。\n"
           if translate else
           "。\n請沿用原文的語言撰寫（原文是英文就用英文整理，不要翻譯成中文），但第一行的「標題：」前綴要保留。\n")
        + f"資料名稱：{doc or '（未命名）'}\n"
        f"這一段所在的章節：{path or '（無章節資訊）'}\n"
        + (f"整份資料的大綱（只用來了解這一段在全文中的位置，不要整理大綱本身）：\n{outline}\n" if outline else "")
        + "\n輸出格式（第一行固定寫標題，其餘用 Markdown）：\n"
          "標題：不超過14字\n"
          "- 條列重點（3～6點；保留條號、數字、年份、人名、案例）\n"
          "- 有定義或條文時，用「**名詞或條號**：內容」\n"
          "**關鍵詞**：詞一、詞二、詞三\n"
          "若原文有兩個以上的對象在比較，或有「要件／效果／例外」這類並列項目，請改用 Markdown 表格呈現。\n"
          "規則：只能依據原文整理，不可加入原文沒有的資訊；不要寫前言或結語；不要整段照抄原文。\n\n"
          + skip_block(style)
          + style_block(style.get("note_rules"), style.get("note_example"),
                        "使用者指定的筆記格式／寫法（優先於上面的預設輸出格式；但第一行仍須是「標題：…」）",
                        "使用者的範例筆記（只模仿版面、用語與詳略程度，不要抄範例裡的內容）")
          + "=== 原文 ===\n" + text)
    reply = llm_text(prompt)
    lines = [l.rstrip() for l in reply.splitlines()]
    while lines and not lines[0].strip():
        lines.pop(0)
    if len(lines) < 2:
        return None
    m = re.match(r"^[#*\s]*標題\s*[：:]\s*(.+)$", lines[0].strip())
    heading = (m.group(1) if m else lines[0]).strip().strip("#*：:  ")[:24]
    content = "\n".join(lines[1:]).strip()
    if not heading or len(content) < 10:
        return None
    return heading, content


def ai_overview(doc, outline, items, translate=True):
    digest = []
    for path, h, c in items:
        digest.append(f"- 〔{path or '全文'}〕{h}：{strip_md(c).replace(chr(10), ' ')[:140]}")
    prompt = (
        "你是大學生的複習筆記助手。以下是同一份資料「各段筆記」的重點，請寫出整份資料的『總覽』，"
        "使用繁體中文與 Markdown，只依據提供的內容，不要加入沒有的資訊，不要寫前言或結語：\n"
        "## 內容架構（用條列呈現各章節之間的邏輯關係）\n"
        "## 核心概念（5～8個，每個一句話）\n"
        "## 複習提醒（容易混淆或需要背誦的地方）\n\n"
        + ("" if translate else "【語言】請沿用各段筆記的語言撰寫總覽，不要翻成中文（上面三個小標題可保留中文）。\n\n")
        + f"資料名稱：{doc}\n"
        + (f"大綱：\n{outline}\n\n" if outline else "\n")
        + "各段筆記：\n" + "\n".join(digest)[:6000])
    reply = llm_text(prompt)
    if len(reply) < 30:
        return None
    return OVERVIEW_TAG + doc[:30], reply


# ====================================================================== 雲端 AI 層（Claude／OpenAI／Ollama）
class AIError(RuntimeError):
    pass


class AIAuthError(AIError):
    pass


class AICapError(AIError):
    pass


_TLS = threading.local()
_AI_LOCK = threading.Lock()
PROVIDERS = {"claude": "Claude（Anthropic）", "openai": "OpenAI", "ollama": "Ollama（本機，只能在自己的電腦用）"}
STT_PROVIDERS = {"openai": "OpenAI Whisper（雲端）", "local": "本機 faster-whisper（只限自己的電腦）"}
# 模型名稱會隨時間更新，網站側邊欄可以直接改，不必改程式
DEFAULT_MODELS = {"claude": "claude-sonnet-5-5", "openai": "gpt-6.1-terra", "ollama": "qwen3:4b"}
DEFAULT_OLLAMA_VISION = "qwen3-vl:4b"
DEFAULT_STT_MODEL = "whisper-1"
DEFAULT_AI_CAP = 300
ANTHROPIC_URL = "https://api.anthropic.com/v1/messages"
OPENAI_URL = "https://api.openai.com/v1"
OPENAI_AUDIO_LIMIT = 24 * 1024 * 1024
AUDIO_SEGMENT_SEC = 900

VISION_PROMPT = (
    "請逐字辨識並轉錄這張課堂筆記圖片中的所有可辨識文字（包含手寫字與 PDF 掃描／手寫內容）。"
    "請使用繁體中文，保留原本的標題、段落、條列與公式順序。"
    "不要摘要、不要改寫、不要自行補充圖片中沒有的內容。"
    "看不清楚的字請標記為「[不確定]」，不要猜測。"
    "只輸出轉錄文字，不要加上前言或說明。"
)


def _secret(name):
    """先看 Streamlit secrets，再看環境變數；都沒有就回傳空字串"""
    try:
        v = st.secrets.get(name)
    except Exception:
        v = None
    if v is None or str(v).strip() == "":
        v = os.environ.get(name, "")
    return str(v).strip()


def owner_key(provider):
    names = {"claude": ("ANTHROPIC_API_KEY", "CLAUDE_API_KEY"), "openai": ("OPENAI_API_KEY",)}.get(provider, ())
    for n in names:
        v = _secret(n)
        if v:
            return v
    return ""


def current_cfg():
    """把目前的 AI 設定打包成一般 dict（可以安全地交給背景執行緒使用）"""
    ss = st.session_state
    keys = {p: (owner_key(p), bool(owner_key(p))) for p in ("claude", "openai")}   # 站長的金鑰：有次數上限
    user_key = (ss.get("user_api_key") or "").strip()
    user_p = None
    if user_key:                                      # 使用者自己的金鑰：不受次數上限，依開頭判斷是哪一家
        user_p = "claude" if user_key.startswith("sk-ant-") else "openai"
        keys[user_p] = (user_key, False)
    forced = _secret("AI_PROVIDER").lower()
    if user_p:
        provider = user_p
    elif forced in PROVIDERS:
        provider = forced
    elif keys["openai"][0]:
        provider = "openai"
    elif keys["claude"][0]:
        provider = "claude"
    else:
        provider = "openai"
    try:
        cap = int(_secret("MAX_AI_CALLS") or DEFAULT_AI_CAP)
    except ValueError:
        cap = DEFAULT_AI_CAP
    return {
        "provider": provider,
        "claude_model": (ss.get("claude_model") or _secret("CLAUDE_MODEL") or DEFAULT_MODELS["claude"]).strip(),
        "openai_model": (ss.get("openai_model") or _secret("OPENAI_MODEL") or DEFAULT_MODELS["openai"]).strip(),
        "ollama_model": (ss.get("ollama_model") or DEFAULT_MODELS["ollama"]).strip(),
        "ollama_vision": (ss.get("ollama_vision") or DEFAULT_OLLAMA_VISION).strip(),
        "stt": ss.get("stt_provider") if ss.get("stt_provider") in STT_PROVIDERS else "openai",
        "stt_model": (_secret("STT_MODEL") or DEFAULT_STT_MODEL).strip(),
        "keys": keys,
        "cap": cap,
        "counter": ss.setdefault("_ai_counter", {"n": 0}),
    }


def get_cfg():
    return getattr(_TLS, "cfg", None) or current_cfg()


class use_cfg:
    """在背景執行緒裡沿用主執行緒的 AI 設定"""

    def __init__(self, cfg):
        self.cfg = cfg

    def __enter__(self):
        _TLS.cfg = self.cfg

    def __exit__(self, *exc):
        _TLS.cfg = None


def provider_ready(cfg, provider=None):
    p = provider or cfg["provider"]
    return True if p == "ollama" else bool(cfg["keys"][p][0])


def _count_call(cfg, provider):
    """使用站長金鑰時才計次，避免被陌生人把額度用光"""
    if provider == "ollama" or not cfg["keys"][provider][1]:
        return
    with _AI_LOCK:
        if cfg["counter"]["n"] >= cfg["cap"]:
            raise AICapError(f"這次連線使用站長金鑰的 AI 次數已達上限（{cfg['cap']} 次）。"
                             "請在側邊欄填入你自己的 API 金鑰後繼續，或重新整理網頁。")
        cfg["counter"]["n"] += 1


def _err_detail(e):
    try:
        raw = e.read().decode("utf-8", errors="replace")
        data = json.loads(raw)
        err = data.get("error", data)
        if isinstance(err, dict):
            return str(err.get("message") or err)[:400]
        return str(err)[:400]
    except Exception:
        return ""


def _http_post(url, headers, body, timeout=240, retries=3):
    last = None
    for attempt in range(retries + 1):
        req = urllib.request.Request(url, data=body, headers=headers, method="POST")
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            detail = _err_detail(e)
            low = detail.lower()
            transient = e.code in (429, 500, 502, 503, 504, 529) and not any(
                w in low for w in ("quota", "credit", "billing", "insufficient"))
            if transient and attempt < retries:
                time.sleep(2 ** attempt * 2)
                continue
            if e.code in (401, 403):
                raise AIAuthError(f"API 金鑰無效或沒有權限（HTTP {e.code}）。{detail}") from e
            if e.code == 404:
                raise AIError(f"找不到這個模型或網址（HTTP 404）。請到側邊欄「AI 設定」確認模型名稱。{detail}") from e
            if e.code == 429:
                raise AIError(f"AI 額度不足或請求太頻繁（HTTP 429）。{detail}") from e
            raise AIError(f"AI 服務回應錯誤（HTTP {e.code}）：{detail or e.reason}") from e
        except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
            last = e
            if attempt < retries:
                time.sleep(2 ** attempt)
                continue
    raise AIError(f"連不上 AI 服務，請稍後再試。（{last}）")


def prepare_image(image_bytes, max_side=2000):
    """縮圖並轉成 JPEG，降低上傳大小與費用；沒有 Pillow 就原樣送出 PNG"""
    if Image is None:
        return image_bytes, "image/png"
    try:
        with Image.open(io.BytesIO(image_bytes)) as im:
            im.load()
            im = im.convert("RGB")
            im.thumbnail((max_side, max_side))
            buf = io.BytesIO()
            im.save(buf, format="JPEG", quality=88)
            return buf.getvalue(), "image/jpeg"
    except Exception:
        return image_bytes, "image/png"


def _claude_call(cfg, prompt, image, max_tokens):
    key = cfg["keys"]["claude"][0]
    if not key:
        raise AIAuthError("尚未設定 Claude API 金鑰。請在側邊欄「AI 設定」填入，或改用 OpenAI。")
    content = []
    if image:
        data, mime = image
        content.append({"type": "image", "source": {"type": "base64", "media_type": mime,
                                                    "data": base64.b64encode(data).decode("ascii")}})
    content.append({"type": "text", "text": prompt})
    payload = {"model": cfg["claude_model"], "max_tokens": int(max_tokens),
               "messages": [{"role": "user", "content": content}]}
    _count_call(cfg, "claude")
    data = _http_post(ANTHROPIC_URL,
                      {"x-api-key": key, "anthropic-version": "2023-06-01", "content-type": "application/json"},
                      json.dumps(payload, ensure_ascii=False).encode("utf-8"),
                      timeout=60 if image else 240, retries=1 if image else 3)
    return "".join(b.get("text", "") for b in data.get("content", []) if b.get("type") == "text")


def _openai_call(cfg, prompt, image, max_tokens):
    key = cfg["keys"]["openai"][0]
    if not key:
        raise AIAuthError("尚未設定 OpenAI API 金鑰。請在側邊欄「AI 設定」填入，或改用 Claude。")
    if image:
        data, mime = image
        content = [{"type": "text", "text": prompt},
                   {"type": "image_url", "image_url": {"url": f"data:{mime};base64,{base64.b64encode(data).decode('ascii')}"}}]
    else:
        content = prompt
    payload = {"model": cfg["openai_model"], "messages": [{"role": "user", "content": content}],
               "max_completion_tokens": max(int(max_tokens) * 2, 2000)}
    _count_call(cfg, "openai")
    data = _http_post(OPENAI_URL + "/chat/completions",
                      {"Authorization": "Bearer " + key, "Content-Type": "application/json"},
                      json.dumps(payload, ensure_ascii=False).encode("utf-8"),
                      timeout=60 if image else 240, retries=1 if image else 3)
    try:
        return data["choices"][0]["message"].get("content") or ""
    except (KeyError, IndexError, TypeError) as e:
        raise AIError("OpenAI 回傳的格式不正確。") from e


def llm_text(prompt, max_tokens=4096):
    """純文字生成：依設定走 Claude／OpenAI／Ollama"""
    cfg = get_cfg()
    p = cfg["provider"]
    if p == "claude":
        return _clean_reply(_claude_call(cfg, prompt, None, max_tokens))
    if p == "openai":
        return _clean_reply(_openai_call(cfg, prompt, None, max_tokens))
    return ollama_generate(prompt, cfg["ollama_model"])


def llm_vision(image_bytes, prompt, max_tokens=4096):
    cfg = get_cfg()
    p = cfg["provider"]
    img = prepare_image(image_bytes)
    if p == "claude":
        return _clean_reply(_claude_call(cfg, prompt, img, max_tokens))
    if p == "openai":
        return _clean_reply(_openai_call(cfg, prompt, img, max_tokens))
    return ollama_vision_transcribe(image_bytes, cfg["ollama_vision"], prompt)


def vision_transcribe(image_bytes):
    """手寫字／掃描頁／圖片 → 文字（預設雲端 AI）"""
    cfg = get_cfg()
    if cfg["provider"] == "ollama":
        return ollama_vision_transcribe(image_bytes, cfg["ollama_vision"])
    text = llm_vision(image_bytes, VISION_PROMPT)
    if not text.strip():
        raise ValueError("AI 沒有回傳辨識文字，請換一張較清楚的圖片。")
    return text


def parallel_map(fn, items, workers=4, progress=None):
    """用多個執行緒同時呼叫 AI。回傳 [(成功與否, 結果或例外), ...]，順序與 items 相同。"""
    cfg = get_cfg()
    if cfg["provider"] == "ollama":
        workers = 1

    def run(i):
        with use_cfg(cfg):
            try:
                return i, True, fn(items[i])
            except Exception as e:
                return i, False, e

    results = [None] * len(items)
    if not items:
        return results
    done = 0
    with ThreadPoolExecutor(max_workers=max(1, workers)) as ex:
        futs = [ex.submit(run, i) for i in range(len(items))]
        for f in as_completed(futs):
            i, ok, v = f.result()
            results[i] = (ok, v)
            done += 1
            if progress:
                progress(done, len(items))
    return results


# ---------------------------------------------------------------------- 分段批次處理（修正逐字稿、翻譯）
SEG_RE = re.compile(r"^@@(\d+)@@[ \t]*$", re.M)
ONLY_RESULT = "（只輸出結果本身，不要加前言、說明或標記。）"


def _pack_batches(texts, max_chars):
    batches, cur, n = [], [], 0
    for i, t in enumerate(texts):
        if cur and n + len(t) > max_chars:
            batches.append(cur)
            cur, n = [], 0
        cur.append(i)
        n += len(t)
    if cur:
        batches.append(cur)
    return batches


def _parse_segments(reply, n):
    parts = SEG_RE.split(reply or "")
    got = {}
    for k in range(1, len(parts) - 1, 2):
        got[int(parts[k])] = parts[k + 1].strip()
    if set(got) != set(range(1, n + 1)):
        return None
    return [got[j] for j in range(1, n + 1)]


def ai_map_segments(texts, instruction, max_chars=3000, progress=None):
    """把多段文字分批送給 AI 處理。回傳 (結果清單, 錯誤訊息清單)；失敗的段落結果是 None。"""
    results = [None] * len(texts)
    batches = _pack_batches(texts, max_chars)

    def tokens(idxs):
        return min(16000, int(sum(len(texts[i]) for i in idxs) * 2) + 800)

    def single(i):
        return llm_text(instruction + "\n\n" + ONLY_RESULT + "\n\n" + texts[i], tokens([i])).strip()

    def run(batch):
        if len(batch) == 1:
            return [single(batch[0])]
        body = "\n\n".join(f"@@{k}@@\n{texts[i]}" for k, i in enumerate(batch, 1))
        reply = llm_text(instruction + f"\n\n共 {len(batch)} 段，每段以單獨一行的「@@編號@@」開頭。"
                         "請依序輸出，並原樣保留每一個「@@編號@@」標記行。\n\n" + body, tokens(batch))
        parsed = _parse_segments(reply, len(batch))
        return parsed if parsed is not None else [single(i) for i in batch]

    outs = parallel_map(run, batches, progress=progress)
    errors = []
    for batch, (ok, v) in zip(batches, outs):
        if ok:
            for i, t in zip(batch, v):
                results[i] = t or None
        else:
            msg = str(v)
            if msg not in errors:
                errors.append(msg)
    return results, errors


def ai_correct_blocks(blocks, hint="", progress=None):
    """修正語音轉文字的錯字、同音字、專有名詞與簡繁。回傳 (新的 blocks, 錯誤清單)。
    只做修正，不摘要；AI 回傳長度差太多的段落會被丟棄、沿用原文。"""
    inst = ("你是課堂錄音逐字稿的校對員。下面是語音辨識（可能有同音錯字、斷句錯誤、簡體字）產生的逐字稿。"
            "請修正：1. 同音或近音的錯字　2. 專有名詞與術語"
            + (f"（科目或名詞提示：{hint}）" if hint.strip() else "")
            + "　3. 標點與斷句　4. 簡體字改為繁體中文。\n"
            "規則：不可摘要、不可刪減或新增內容、不可改變語意與口語語氣；沒把握的字詞保持原樣。")
    texts = [b[0] for b in blocks]
    outs, errors = ai_map_segments(texts, inst, 3000, progress)
    fixed = []
    for (orig, loc), new in zip(blocks, outs):
        ok = new and 0.6 <= len(new) / max(1, len(orig)) <= 1.5
        fixed.append((new if ok else orig, loc))
    return fixed, errors


# ---------------------------------------------------------------------- 翻譯
def is_english(text):
    t = text or ""
    letters = len(re.findall(r"[A-Za-z]", t))
    cjk = len(re.findall(r"[一-鿿]", t))
    return letters >= 30 and letters > cjk * 3


TRANSLATE_TARGETS = {
    "繁體中文": ("你是專業的學術翻譯。請把以下內容翻譯成繁體中文（台灣用語）。"
              "規則：忠實翻譯，不摘要、不省略、不加評論；保留 Markdown 格式、表格、條列、數字與公式；"
              "專有名詞第一次出現時，在中文後面用括號附上英文原文（例如「梯度下降（gradient descent）」）；"
              "人名與程式碼維持原樣。"),
    "English": ("You are a professional academic translator. Translate the following text into clear, "
                "natural English. Be faithful: do not summarize, omit or add commentary. Keep Markdown, "
                "tables, lists, numbers and formulas unchanged."),
    "Deutsch": ("You are a professional academic translator. Translate the following text into clear, natural "
                "German (Deutsch). Be faithful: do not summarize, omit or add commentary. Keep Markdown, "
                "tables, lists, numbers and formulas unchanged. Keep proper names and code as they are."),
    "日本語": ("You are a professional academic translator. Translate the following text into clear, natural "
             "Japanese (日本語). Be faithful: do not summarize, omit or add commentary. Keep Markdown, "
             "tables, lists, numbers and formulas unchanged. Keep proper names and code as they are."),
}
TRANSLATE_LABELS = {"繁體中文": "繁體中文", "簡體中文": "簡體中文", "English（英文）": "English", "日本語（日文）": "日本語",
                    "한국어（韓文）": "한국어", "Deutsch（德文）": "Deutsch", "Français（法文）": "Français",
                    "Español（西班牙文）": "Español", "Italiano（義大利文）": "Italiano", "Português（葡萄牙文）": "Português",
                    "Русский（俄文）": "Русский", "Tiếng Việt（越南文）": "Tiếng Việt", "ภาษาไทย（泰文）": "ภาษาไทย",
                    "Bahasa Indonesia（印尼文）": "Bahasa Indonesia", "العربية（阿拉伯文）": "العربية"}
OTHER_LANG = "其他語言（自己輸入）"


def translate_instruction(target):
    if target in TRANSLATE_TARGETS:
        return TRANSLATE_TARGETS[target]
    return (f"You are a professional academic translator. Translate the following text into clear, natural {target}. "
            "Be faithful: do not summarize, omit or add commentary. Keep Markdown, tables, lists, numbers and "
            "formulas unchanged. Keep proper names and code as they are.")


def _tkey(target, text):
    return hashlib.sha1((target + "\n" + text).encode("utf-8")).hexdigest()


def translate_texts(store, texts, target="繁體中文", progress=None):
    """翻譯多段文字，結果快取在資料庫（同一段不會重複花錢）。回傳 (譯文清單, 錯誤清單)"""
    keys = [_tkey(target, t) for t in texts]
    cached = store.get_translations(keys)
    out = [cached.get(k) for k in keys]
    todo = [i for i, v in enumerate(out) if v is None and texts[i].strip()]
    errors = []
    if todo:
        res, errors = ai_map_segments([texts[i] for i in todo], translate_instruction(target), 3000, progress)
        rows = []
        for i, r in zip(todo, res):
            if r:
                out[i] = r
                rows.append((keys[i], target, r))
        store.put_translations(rows)
    return out, errors


# ---------------------------------------------------------------------- AI 出題
def _extract_json(text):
    t = (text or "").strip()
    i, j = t.find("{"), t.rfind("}")
    if i < 0 or j <= i:
        return None
    try:
        data = json.loads(t[i:j + 1])
    except ValueError:
        return None
    return data if isinstance(data, dict) else None


def ai_make_question(heading, content, desired, src_text="", style=None):
    style = style or {}
    """請 AI 依筆記出一題。格式不合就回傳 None（呼叫端會改用離線規則出題）。"""
    material = f"筆記標題：{heading}\n筆記內容：\n{content[:2500]}"
    if src_text:
        material += f"\n\n對應原文（供查證）：\n{src_text[:1500]}"
    common = ("只能使用下方資料中有的資訊，不可編造；題目要能獨立閱讀，不要出現「筆記」「上文」「根據資料」等字眼；"
              "使用與資料相同的語言（資料是中文就用繁體中文）。只輸出 JSON，不要其他文字或程式碼框。\n\n")
    if desired == "選擇題":
        prompt = ("你是大學考試的命題老師。請根據資料出 1 題四選一的選擇題，測驗一個重要概念。\n" + common +
                  '格式：{"prompt":"題目","options":["選項1","選項2","選項3","選項4"],'
                  '"answer":"必須與其中一個選項文字完全相同","explanation":"為什麼這個答案正確，並點出常見誤解"}\n'
                  "選項要互斥且長度相近，錯誤選項要似是而非，不可使用「以上皆是／皆非」。\n\n" + material)
    else:
        prompt = ("你是大學考試的命題老師。請根據資料出 1 題簡答／申論題（非選擇題），測驗理解與應用。\n" + common +
                  '格式：{"prompt":"題目","answer":"參考答案（條列重點）","rubric":"評分指引：列出得分的關鍵點",'
                  '"explanation":"補充說明"}\n'
                  + style_block(style.get("written_rules"), style.get("written_example"),
                                "使用者指定的「參考答案」寫法與格式（answer 與 rubric 欄位請依此撰寫，仍須輸出 JSON）",
                                "使用者的範例答案（只模仿寫法、結構與詳略程度，不要抄範例裡的內容）")
                  + "\n" + material)
    data = _extract_json(llm_text(prompt, 2000))
    if not data or not str(data.get("prompt", "")).strip():
        return None
    q = {"prompt": str(data["prompt"]).strip(), "explanation": str(data.get("explanation", "")).strip(),
         "question_type": desired}
    if desired == "選擇題":
        opts = [str(o).strip() for o in (data.get("options") or []) if str(o).strip()]
        ans = str(data.get("answer", "")).strip()
        if len(opts) != 4 or len(set(opts)) != 4:
            return None
        if ans not in opts:
            m = re.fullmatch(r"[（(]?([A-Da-d1-4])[）).]?", ans)
            if not m:
                return None
            ans = opts["ABCD1234".index(m.group(1).upper()) % 4]
        random.shuffle(opts)
        q.update(options=opts, answer=ans, rubric="")
    else:
        ans = data.get("answer", "")
        if isinstance(ans, list):
            ans = "\n".join("- " + str(x) for x in ans)
        q.update(options=[], answer=str(ans).strip(), rubric=str(data.get("rubric", "")).strip())
        if not q["answer"]:
            return None
    return q


# ---------------------------------------------------------------------- 雲端語音轉文字（OpenAI）
def _multipart(fields, file_field, filename, file_bytes, mime):
    boundary = "----notequiz" + uuid.uuid4().hex
    parts = []
    for k, v in fields.items():
        parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode("utf-8"))
    parts.append((f'--{boundary}\r\nContent-Disposition: form-data; name="{file_field}"; filename="{filename}"\r\n'
                  f"Content-Type: {mime}\r\n\r\n").encode("utf-8") + file_bytes + b"\r\n")
    parts.append(f"--{boundary}--\r\n".encode("utf-8"))
    return b"".join(parts), f"multipart/form-data; boundary={boundary}"


def _media_seconds(path):
    probe = shutil.which("ffprobe")
    if not probe:
        return None
    try:
        r = subprocess.run([probe, "-v", "error", "-show_entries", "format=duration", "-of",
                            "default=nw=1:nk=1", path], capture_output=True, text=True, timeout=60)
        return float(r.stdout.strip())
    except (OSError, ValueError, subprocess.SubprocessError):
        return None


def prepare_audio_chunks(path, workdir, seg_seconds=AUDIO_SEGMENT_SEC):
    """把長錄音壓成單聲道低位元率 mp3 並切段（每段遠小於 OpenAI 的 25 MB 上限）。
    回傳 [(檔案路徑, 起始秒數, 長度秒數或 None)]"""
    ffmpeg = shutil.which("ffmpeg")
    ext = os.path.splitext(path)[1].lower()
    if not ffmpeg:
        if os.path.getsize(path) <= OPENAI_AUDIO_LIMIT and ext in (".mp3", ".mp4", ".m4a", ".wav", ".ogg", ".flac"):
            return [(path, 0.0, None)]
        raise ValueError("這個錄音超過 25 MB，需要 ffmpeg 才能壓縮切段。部署時請在 packages.txt 加上 ffmpeg。")
    pattern = os.path.join(workdir, "part_%03d.mp3")
    cmd = [ffmpeg, "-v", "error", "-y", "-i", path, "-vn", "-ac", "1", "-ar", "16000", "-c:a", "libmp3lame",
           "-b:a", "32k", "-f", "segment", "-segment_time", str(seg_seconds), "-reset_timestamps", "1", pattern]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=3600)
    except subprocess.TimeoutExpired as e:
        raise ValueError("壓縮錄音花太久，請先把錄音剪短再上傳。") from e
    parts = sorted(glob.glob(os.path.join(workdir, "part_*.mp3")))
    if r.returncode != 0 or not parts:
        raise ValueError("此音檔無法讀取，請轉成 mp3 或 m4a 再試。")
    return [(p, float(i * seg_seconds), _media_seconds(p)) for i, p in enumerate(parts)]


def _spread_text(text, offset, dur):
    """沒有時間戳記時，依字數把一段文字平均分配到這段錄音的時間範圍"""
    sents = split_sentences(text) or [text]
    total = max(1, sum(len(s) for s in sents))
    t, out = offset, []
    for s in sents:
        d = dur * len(s) / total
        out.append((t, t + d, s))
        t += d
    return out


def _openai_transcribe_bytes(cfg, data, language, prompt, offset, dur):
    key = cfg["keys"]["openai"][0]
    if not key:
        raise AIAuthError("語音轉文字需要 OpenAI API 金鑰。請在側邊欄「AI 設定」填入，"
                          "或把語音轉文字改成本機 faster-whisper（只能在自己的電腦用）。")
    _count_call(cfg, "openai")

    def post(fmt):
        fields = {"model": cfg["stt_model"], "response_format": fmt}
        if language:
            fields["language"] = language
        if prompt:
            fields["prompt"] = prompt
        body, ctype = _multipart(fields, "file", "audio.mp3", data, "audio/mpeg")
        return _http_post(OPENAI_URL + "/audio/transcriptions",
                          {"Authorization": "Bearer " + key, "Content-Type": ctype}, body, timeout=600)

    try:
        res = post("verbose_json")
    except AIError as e:
        if "response_format" not in str(e) and "verbose_json" not in str(e) and "HTTP 400" not in str(e):
            raise
        res = post("json")                      # 有些模型不提供時間戳記
    segs = [(offset + float(s.get("start", 0)), offset + float(s.get("end", 0)), (s.get("text") or "").strip())
            for s in (res.get("segments") or []) if (s.get("text") or "").strip()]
    if segs:
        return segs
    text = (res.get("text") or "").strip()
    return _spread_text(text, offset, dur or AUDIO_SEGMENT_SEC) if text else []


def read_audio_cloud(path, language="", hint="", progress=None):
    cfg = get_cfg()
    prompt = ("以下是繁體中文的課堂內容。" if language == "zh" else "") + (hint or "")[:200]
    segs = []
    with tempfile.TemporaryDirectory() as wd:
        chunks = prepare_audio_chunks(path, wd)
        for i, (p, offset, dur) in enumerate(chunks):
            with open(p, "rb") as f:
                segs += _openai_transcribe_bytes(cfg, f.read(), language, prompt, offset, dur)
            if progress:
                progress(int((i + 1) * 100 / len(chunks)))
    if not segs:
        raise ValueError("沒有辨識到任何語音內容。請確認錄音有聲音，或改選語言。")
    return segments_to_blocks([(s, e, t) for s, e, t in segs])


# ====================================================================== 行事曆（事件、.ics 匯入／匯出、Google 連結）
TZ = ZoneInfo("Asia/Taipei")
EVENT_KINDS = ["事件", "考試", "作業", "上課", "複習", "其他"]
KIND_COLORS = {"考試": "#c62828", "作業": "#e65100", "上課": "#1565c0", "複習": "#2e7d32",
               "事件": "#6a1b9a", "其他": "#546e7a"}
MAX_ICS_BYTES = 3 * 1024 * 1024
NTU_CAL_URL = ("https://calendar.google.com/calendar/ical/4e9151492f9f103bc0aea042bf33c487e4f1b020684b48da67240db6d21b4517"
               "%40group.calendar.google.com/public/basic.ics")


def today_tw():
    return datetime.now(TZ).date()


def fetch_bytes(url, max_bytes=MAX_ICS_BYTES):
    """下載行事曆網址（webcal:// 會自動換成 https://），同樣會擋掉內網位址"""
    url = re.sub(r"^webcal://", "https://", (url or "").strip(), flags=re.I)
    _check_public_url(url)
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (NoteQuiz)"})
    with urllib.request.build_opener(_SafeRedirect).open(req, timeout=20) as resp:
        data = resp.read(max_bytes + 1)
    if len(data) > max_bytes:
        raise ValueError("行事曆檔案超過 3 MB，已停止下載。")
    return data


def _to_local_str(v, all_day):
    if all_day:
        return v.isoformat()
    if v.tzinfo is not None:
        v = v.astimezone(TZ).replace(tzinfo=None)
    return v.strftime("%Y-%m-%dT%H:%M")


def parse_ics(data, start_d, end_d, limit=5000):
    """把 .ics 轉成事件清單（會展開重複事件，例如每週上課）。時間一律換成台北時間。"""
    try:
        import icalendar
        import recurring_ical_events
    except ImportError as e:
        raise ValueError("缺少 icalendar 與 recurring-ical-events 套件，請確認 requirements.txt 已安裝。") from e
    try:
        cal = icalendar.Calendar.from_ical(data)
    except Exception as e:
        raise ValueError("無法讀取這個行事曆檔案，請確認是 .ics 格式。") from e
    out = []
    for c in recurring_ical_events.of(cal).between(start_d, end_d):
        if len(out) >= limit:
            break
        if c.get("DTSTART") is None:
            continue
        ds = c.decoded("DTSTART")
        all_day = not isinstance(ds, datetime)
        try:
            de = c.decoded("DTEND") if c.get("DTEND") is not None else None
        except Exception:
            de = None
        start = _to_local_str(ds, all_day)
        if all_day:
            last = (de - timedelta(days=1)) if (de is not None and de > ds + timedelta(days=1)) else ds
            end = last.isoformat()
        else:
            end = _to_local_str(de, False) if de is not None else ""
        out.append({"title": str(c.get("SUMMARY", "")).strip() or "（無標題）", "start": start, "end": end,
                    "all_day": all_day, "location": str(c.get("LOCATION", "") or ""),
                    "description": str(c.get("DESCRIPTION", "") or "")[:1000],
                    "uid": str(c.get("UID", ""))})
    return out


def _ics_escape(s):
    return (s or "").replace("\\", "\\\\").replace(";", "\\;").replace(",", "\\,").replace("\r\n", "\\n").replace("\n", "\\n")


def _ics_fold(line):
    raw, out = line.encode("utf-8"), []
    while len(raw) > 75:
        cut = 75
        while cut > 0 and (raw[cut] & 0xC0) == 0x80:      # 不要切在中文字的中間
            cut -= 1
        out.append(raw[:cut].decode("utf-8"))
        raw = b" " + raw[cut:]
    out.append(raw.decode("utf-8"))
    return "\r\n".join(out)


def _utc_stamp(local_iso):
    d = datetime.strptime(local_iso[:16], "%Y-%m-%dT%H:%M").replace(tzinfo=TZ)
    return d.astimezone(ZoneInfo("UTC")).strftime("%Y%m%dT%H%M%SZ")


def event_end_exclusive_date(e):
    last = datetime.strptime((e.get("end_at") or e["start_at"])[:10], "%Y-%m-%d").date()
    return last + timedelta(days=1)


def build_ics(events, cal_name="Note & Quiz"):
    """產生標準 .ics（Google、Apple、Samsung 行事曆都能匯入）"""
    stamp = datetime.now(ZoneInfo("UTC")).strftime("%Y%m%dT%H%M%SZ")
    lines = ["BEGIN:VCALENDAR", "VERSION:2.0", "PRODID:-//Note & Quiz//ZH-TW//", "CALSCALE:GREGORIAN",
             "METHOD:PUBLISH", "X-WR-CALNAME:" + _ics_escape(cal_name), "X-WR-TIMEZONE:Asia/Taipei"]
    for e in events:
        lines += ["BEGIN:VEVENT", "UID:" + (e.get("uid") or f"{e['event_id']}@notequiz"), "DTSTAMP:" + stamp]
        if e["all_day"]:
            lines.append("DTSTART;VALUE=DATE:" + e["start_at"][:10].replace("-", ""))
            lines.append("DTEND;VALUE=DATE:" + event_end_exclusive_date(e).strftime("%Y%m%d"))
        else:
            s = e["start_at"][:16]
            en = (e.get("end_at") or "")[:16] or (datetime.strptime(s, "%Y-%m-%dT%H:%M") + timedelta(hours=1)).strftime("%Y-%m-%dT%H:%M")
            lines.append("DTSTART:" + _utc_stamp(s))
            lines.append("DTEND:" + _utc_stamp(en))
        lines.append("SUMMARY:" + _ics_escape(e["title"]))
        if e.get("location"):
            lines.append("LOCATION:" + _ics_escape(e["location"]))
        if e.get("description"):
            lines.append("DESCRIPTION:" + _ics_escape(e["description"]))
        lines.append("CATEGORIES:" + _ics_escape(e.get("kind") or "事件"))
        lines.append("END:VEVENT")
    lines.append("END:VCALENDAR")
    return ("\r\n".join(_ics_fold(x) for x in lines) + "\r\n").encode("utf-8")


def google_event_url(e):
    """一鍵加到 Google 行事曆的連結（不需要登入授權，點開後在 Google 確認儲存）"""
    if e["all_day"]:
        dates = e["start_at"][:10].replace("-", "") + "/" + event_end_exclusive_date(e).strftime("%Y%m%d")
    else:
        s = e["start_at"][:16]
        en = (e.get("end_at") or "")[:16] or (datetime.strptime(s, "%Y-%m-%dT%H:%M") + timedelta(hours=1)).strftime("%Y-%m-%dT%H:%M")
        dates = s.replace("-", "").replace(":", "") + "00/" + en.replace("-", "").replace(":", "") + "00"
    q = {"action": "TEMPLATE", "text": e["title"], "dates": dates, "ctz": "Asia/Taipei",
         "details": e.get("description") or "", "location": e.get("location") or ""}
    return "https://calendar.google.com/calendar/render?" + urlencode(q)


def event_days(e):
    """事件涵蓋的每一天（日期字串清單）"""
    d1 = datetime.strptime(e["start_at"][:10], "%Y-%m-%d").date()
    d2 = datetime.strptime((e.get("end_at") or e["start_at"])[:10], "%Y-%m-%d").date()
    if d2 < d1 or (d2 - d1).days > 400:
        d2 = d1
    return [(d1 + timedelta(days=i)).isoformat() for i in range((d2 - d1).days + 1)]


def event_time_label(e):
    if e["all_day"]:
        return "全天"
    s = e["start_at"][11:16]
    en = (e.get("end_at") or "")[11:16]
    return f"{s}–{en}" if en else s


def color_ok(c):
    """只接受 #RRGGBB，避免顏色欄位被塞進奇怪的內容"""
    return c if isinstance(c, str) and re.fullmatch(r"#[0-9a-fA-F]{6}", c) else ""


def ev_color(e):
    return color_ok(e.get("color")) or KIND_COLORS.get(e.get("kind"), "#6a1b9a")


def month_grid_html(year, month, events, reviews, today):
    """用 HTML 畫月曆；所有文字都先跳脫，避免匯入的行事曆內容夾帶 HTML"""
    by_day = {}
    for e in events:
        for d in event_days(e):
            by_day.setdefault(d, []).append(e)
    css = ("<style>.nq-cal{border-collapse:collapse;width:100%;table-layout:fixed}"
           ".nq-cal th{padding:4px;font-size:.8rem;opacity:.7}"
           ".nq-cal td{border:1px solid rgba(128,128,128,.35);vertical-align:top;height:96px;padding:3px;overflow:hidden}"
           ".nq-cal .d{font-size:.8rem;opacity:.75}.nq-cal .t{background:rgba(255,75,75,.15)}"
           ".nq-cal .ev{font-size:.68rem;color:#fff;border-radius:3px;padding:0 4px;margin-top:2px;"
           "white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.nq-cal .more{font-size:.68rem;opacity:.7}</style>")
    rows = ["<tr>" + "".join(f"<th>{w}</th>" for w in "日一二三四五六") + "</tr>"]
    for week in pycal.Calendar(firstweekday=6).monthdayscalendar(year, month):
        cells = []
        for day in week:
            if not day:
                cells.append("<td></td>")
                continue
            iso = f"{year:04d}-{month:02d}-{day:02d}"
            items = []
            n = reviews.get(iso, 0)
            if n:
                items.append((KIND_COLORS["複習"], f"🔁 複習 {n} 則"))
            for e in by_day.get(iso, []):
                tm = "" if e["all_day"] else e["start_at"][11:16] + " "
                items.append((ev_color(e), tm + e["title"]))
            body = "".join(f'<div class="ev" style="background:{c}" title="{html_lib.escape(t)}">{html_lib.escape(t)}</div>'
                           for c, t in items[:3])
            if len(items) > 3:
                body += f'<div class="more">＋{len(items) - 3} 項</div>'
            cls = ' class="t"' if iso == today.isoformat() else ""
            cells.append(f'<td{cls}><div class="d">{day}</div>{body}</td>')
        rows.append("<tr>" + "".join(cells) + "</tr>")
    return css + '<table class="nq-cal">' + "".join(rows) + "</table>"


# ====================================================================== 關鍵字搜尋（自動上網找資料）
def _strip_tags(s):
    return html_lib.unescape(re.sub(r"<[^>]+>", "", s or "")).strip()


SEARCH_SITES = {"PTT": "ptt.cc", "Vocus": "vocus.cc", "Dcard": "dcard.tw", "Medium": "medium.com"}
SEARCH_SOURCES = ["PTT", "Vocus", "Dcard", "Medium", "一般網頁"]
SEARCH_DEFAULT = ["一般網頁"]


def web_search(query, sources=("一般網頁",), max_results=6):
    """關鍵字 → 網頁清單。預設搜尋一般網頁；PTT、vocus、Dcard、Medium 為額外來源，用 ddgs（免金鑰）限定網站搜尋。
    任何一個來源失敗都不會讓整個搜尋失敗。回傳 (結果清單, 提醒訊息清單)"""
    q = (query or "").strip()
    results, notes, seen = [], [], set()

    def add(title, url, snippet, src):
        if url and url not in seen and re.match(r"https?://", url):
            seen.add(url)
            results.append({"title": (title or url)[:100], "url": url, "snippet": (snippet or "")[:200], "src": src})

    ddg_names = [n for n in sources if n in SEARCH_SITES or n == "一般網頁"]
    if ddg_names:
        try:
            try:
                from ddgs import DDGS
            except ImportError:
                from duckduckgo_search import DDGS
        except ImportError:
            DDGS = None
            notes.append("尚未安裝網頁搜尋套件（ddgs），無法搜尋。")
        if DDGS is not None:
            ordered = [n for n in ddg_names if n == "一般網頁"] + [n for n in ddg_names if n != "一般網頁"]

            def explain(e):
                low = (type(e).__name__ + " " + str(e)).lower()
                if any(w in low for w in ("ratelimit", "429", "403", "forbidden", "too many")):
                    return "搜尋引擎暫時限制了這個網站的請求（限流）"
                if any(w in low for w in ("timeout", "timed out", "connect")):
                    return "連線搜尋引擎逾時"
                return f"{type(e).__name__}：{str(e)[:80]}"

            with DDGS() as d:
                for idx, name in enumerate(ordered):
                    site = SEARCH_SITES.get(name)
                    # 一般網頁排除四個社群網站（它們是獨立的額外來源，勾選才搜）
                    exclude = " ".join(f"-site:{v}" for v in SEARCH_SITES.values())
                    query = f"{q} site:{site}" if site else f"{q} {exclude}"
                    hits, last_err = None, None
                    for attempt, extra in enumerate(({}, {"backend": "bing"})):   # 第一次用預設，失敗再換搜尋來源重試一次
                        try:
                            hits = d.text(query, region="tw-tzh", max_results=max_results, **extra) or []
                            last_err = None
                            break
                        except Exception as e:
                            last_err = e
                            time.sleep(1.5)
                    if last_err is not None:
                        notes.append(f"{name}：搜尋未成功（{explain(last_err)}）。請稍後再試，或直接貼上文章網址、把內容存成 .txt 上傳。")
                    else:
                        n_before = len(results)
                        for r in hits:
                            href = r.get("href") or ""
                            if site and site not in (urlparse(href).hostname or ""):
                                continue
                            add(r.get("title"), href, r.get("body"), name)
                        if len(results) == n_before:
                            notes.append(f"{name} 沒有找到結果。")
                    if idx < len(ordered) - 1:
                        time.sleep(1.0)                      # 連續查詢隔一秒，降低被限流的機會

    return results, notes


def _fetch_wikipedia(lang, title, url):
    api = (f"https://{lang}.wikipedia.org/w/api.php?action=query&prop=extracts&explaintext=1&exlimit=1&redirects=1"
           f"&format=json&utf8=1&titles={quote(title)}")
    data = json.loads(fetch_bytes(api, 4 * 1024 * 1024).decode("utf-8", errors="replace"))
    pages = (data.get("query", {}) or {}).get("pages", {})
    page = next(iter(pages.values()), {})
    text = (page.get("extract") or "").strip()
    if not text:
        raise ValueError("維基百科找不到這個頁面的內容。")
    lines = []
    for ln in text.splitlines():
        m = re.match(r"^(={2,6})\s*(.+?)\s*\1\s*$", ln)
        lines.append(("#" * min(len(m.group(1)) - 1, 3) + " " + m.group(2)) if m else ln)
    return page.get("title") or title, [("\n".join(lines), url)]


# ====================================================================== Markdown 轉 HTML／視窗排版
def _inline_html(s):
    s = html_lib.escape(s)
    s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", s)
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", s)


def _is_sep_row(line):
    return "|" in line and "-" in line and re.fullmatch(r"[\s|:\-]+", line) is not None


def _cells(line):
    return [c.strip() for c in line.strip().strip("|").split("|")]


HTML_CSS = """
body{font-family:"Microsoft JhengHei","Noto Sans TC",sans-serif;max-width:860px;margin:2rem auto;padding:0 1rem;
line-height:1.75;color:#222}
h1{border-bottom:3px solid #1a237e;padding-bottom:.3rem;color:#1a237e}
h2{margin-top:2rem;border-left:6px solid #1a237e;padding-left:.6rem;color:#1a237e}
h3{margin-top:1.4rem;color:#37474f}
table{border-collapse:collapse;margin:.8rem 0;width:100%}th,td{border:1px solid #bbb;padding:.35rem .6rem;text-align:left;
vertical-align:top}th{background:#e8eaf6}blockquote{margin:.4rem 0;color:#777;border-left:3px solid #ccc;padding-left:.8rem}
code{background:#f3f3f3;padding:0 .25rem}ul{padding-left:1.4rem}
@media print{body{margin:0;max-width:none}}
"""


def md_to_html(md, title="筆記"):
    lines, out, i, in_list = md.splitlines(), [], 0, False

    def close_list():
        nonlocal in_list
        if in_list:
            out.append("</ul>")
            in_list = False

    while i < len(lines):
        s = lines[i].rstrip()
        i += 1
        if not s.strip():
            close_list()
            continue
        if s.lstrip().startswith("|"):
            close_list()
            rows = [s]
            while i < len(lines) and lines[i].lstrip().startswith("|"):
                rows.append(lines[i].rstrip())
                i += 1
            has_head = len(rows) > 1 and _is_sep_row(rows[1])
            body = [r for r in (rows[2:] if has_head else rows) if not _is_sep_row(r)]
            out.append("<table>")
            if has_head:
                out.append("<tr>" + "".join(f"<th>{_inline_html(c)}</th>" for c in _cells(rows[0])) + "</tr>")
            for r in body:
                out.append("<tr>" + "".join(f"<td>{_inline_html(c)}</td>" for c in _cells(r)) + "</tr>")
            out.append("</table>")
            continue
        m = re.match(r"^(#{1,6})\s+(.*)", s)
        if m:
            close_list()
            lv = len(m.group(1))
            out.append(f"<h{lv}>{_inline_html(m.group(2))}</h{lv}>")
            continue
        m = re.match(r"^\s*(?:[-*•]|\d+[.)])\s+(.*)", s)
        if m:
            if not in_list:
                out.append("<ul>")
                in_list = True
            out.append(f"<li>{_inline_html(m.group(1))}</li>")
            continue
        close_list()
        if s.lstrip().startswith(">"):
            out.append(f"<blockquote>{_inline_html(s.lstrip()[1:].strip())}</blockquote>")
        else:
            out.append(f"<p>{_inline_html(s)}</p>")
    close_list()
    return (f"<!DOCTYPE html><html lang='zh-Hant'><head><meta charset='utf-8'><title>{html_lib.escape(title)}</title>"
            f"<style>{HTML_CSS}</style></head><body>\n" + "\n".join(out) + "\n</body></html>")


def build_export_md(notes):
    out, cur_src, cur_sec = [], None, None
    for n in notes:
        if n["src_id"] != cur_src:
            out.append(f"# {n['src_name']}\n")
            cur_src, cur_sec = n["src_id"], None
        if n["heading"].startswith(OVERVIEW_TAG):
            body = re.sub(r"(?m)^(#{1,5}) ", lambda m: "#" + m.group(1) + " ", n["content"])
            out.append(f"## 總覽\n\n{body}\n")
            continue
        sec = section_of(n["location"], 2)
        if sec != cur_sec:
            if sec:
                out.append(f"## {sec}\n")
            cur_sec = sec
        out.append(f"### {dot(n['status'])} {n['heading']}（{n['status']}）\n\n{n['content']}\n\n> 來源：{n['location']}\n")
    return "\n".join(out)


def make_question(content, freq, pool):
    for sent in split_sentences(content):
        if len(sent) < 8:
            continue
        cands = {t for t in extract_terms(sent) if freq[t] >= 2}
        if not cands:
            continue
        ans = max(cands, key=lambda t: (freq[t] * len(t) ** 2, len(t)))
        low = sent.lower()
        distract = [t for t in pool if t != ans and t not in low and ans not in t and t not in ans
                    and is_cjk(t) == is_cjk(ans) and abs(len(t) - len(ans)) <= 1]
        random.shuffle(distract)
        opts = [ans] + distract[:3]
        if len(opts) < 3:
            continue
        random.shuffle(opts)
        prompt = re.sub(re.escape(ans), "＿＿＿", sent, flags=re.I)
        return {"prompt": prompt, "options": opts, "answer": ans, "explanation": sent}
    return None


def make_written_question(heading, content):
    sents = split_sentences(content)
    if not sents:
        return None
    key_sent = sents[0]
    prompt = f"請依據「{heading}」的重點，說明並分析：{key_sent}"
    answer = "\n".join("- " + s for s in sents[:3])
    return {
        "prompt": prompt,
        "options": [],
        "answer": answer,
        "explanation": "\n".join(sents[:4]),
        "question_type": "非選題",
        "rubric": "能清楚陳述核心概念、條列重點與邏輯關聯即為達標。"
    }


# ====================================================================== 讀取各種素材
class TextExtractor(HTMLParser):
    def __init__(self):
        super().__init__()
        self.title, self.parts, self._skip, self._in_title = "", [], 0, False

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "noscript"):
            self._skip += 1
        elif tag == "title":
            self._in_title = True

    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript") and self._skip > 0:
            self._skip -= 1
        elif tag == "title":
            self._in_title = False

    def handle_data(self, data):
        s = data.strip()
        if not s:
            return
        if self._in_title:
            self.title += s
        elif self._skip == 0:
            self.parts.append(s)


def read_txt(path):
    with open(path, "rb") as f:
        raw = f.read(MAX_FILE + 1)
    if len(raw) > MAX_FILE:
        raise ValueError("檔案超過上限，請拆成幾個小檔再上傳。")
    text = None
    for enc in ("utf-8-sig", "big5", "gb18030"):
        try:
            text = raw.decode(enc)
            break
        except UnicodeDecodeError:
            continue
    if text is None:
        text = raw.decode("utf-8", errors="replace")
    blocks, cur, start = [], [], 1
    for i, line in enumerate(text.splitlines(), 1):
        if line.strip():
            if not cur:
                start = i
            cur.append(line.strip())
        elif cur:
            blocks.append(("\n".join(cur), f"第{start}行起"))
            cur = []
    if cur:
        blocks.append(("\n".join(cur), f"第{start}行起"))
    return blocks


def ollama_vision_transcribe(image_bytes, model, prompt=None):
    if not model.strip():
        raise ValueError("尚未設定 Ollama 視覺模型名稱。")
    payload = {
        "model": model.strip(),
        "prompt": prompt or VISION_PROMPT,
        "images": [base64.b64encode(image_bytes).decode("ascii")],
        "stream": False,
        "options": {"temperature": 0}
    }
    result = ollama_request("/api/generate", payload, timeout=300)
    if result.get("error"):
        raise RuntimeError(f"Ollama 回報錯誤：{result['error']}")
    text = _clean_reply(result.get("response", ""))
    if not text:
        raise ValueError("Ollama 視覺模型沒有回傳辨識文字，請檢查模型或圖片品質。")
    return text


def image_to_bytes(path):
    if Image is None:
        raise ValueError("讀取圖片需要 Pillow，請執行：py -m pip install pillow")
    with Image.open(path) as im:
        im.load()
        im = im.convert("RGB")
        im.thumbnail((2400, 2400))
        buffer = io.BytesIO()
        im.save(buffer, format="PNG")
        return buffer.getvalue()


def pdf_layer_bad(text):
    """只檢查明顯編碼異常，不以語言或常用字比例判斷。"""
    t = re.sub(r"\s+", "", text or "")
    if not t:
        return True
    odd = sum(unicodedata.category(c) in ("Co", "Cc", "Cs") or c == "\ufffd" for c in t)
    return odd / len(t) > 0.03 or not any(c.isalnum() for c in t)


def read_pdf(path, use_vision=False, vision_model="qwen3-vl:4b", warn=None,
             progress=None, mode=None, ocr_lang=OCR_LANG, page_progress=None):
    if fitz is None:
        raise ValueError("PDF 讀取需要 PyMuPDF。")
    mode = mode or ("vision" if use_vision else "auto")
    if mode not in ("fast", "auto", "vision"):
        raise ValueError("未知 PDF 解析模式。")
    blocks, skipped = [], []
    try:
        import pymupdf4llm
    except ImportError:
        pymupdf4llm = None
    markdown_error = None
    vision_disabled = False
    with fitz.open(path) as doc:
        if doc.needs_pass:
            raise ValueError("這份 PDF 有密碼故無法開啟，請於 PDF 軟體解除密碼後上傳。")
        toc_by_page = {}
        for level, title, page_no, *rest in doc.get_toc():
            toc_by_page.setdefault(page_no, []).append("#" * min(max(level, 1), 3) + " " + title)
        for i, page in enumerate(doc, 1):
            def report(method):
                if progress:
                    progress(f"第 {i}/{len(doc)} 頁：{method}")
                if page_progress:
                    page_progress(i - 1, len(doc))
            try:
                report("讀取文字層")
                raw = page.get_text(sort=True).strip()
                # 短標題頁保留；只有短文字且含圖片時才嘗試 OCR。
                needs_ocr = pdf_layer_bad(raw) or (len(re.sub(r"\s+", "", raw)) < 8 and bool(page.get_images()))
                text, method = raw, "文字層"
                if not needs_ocr and pymupdf4llm is not None and markdown_error is None:
                    try:
                        report("PyMuPDF4LLM 結構解析")
                        result = pymupdf4llm.to_markdown(doc, pages=[i-1], use_ocr=False, show_progress=False)
                        if isinstance(result, str) and result.strip() and not pdf_layer_bad(result):
                            text, method = result.strip(), "Markdown"
                    except Exception as e:
                        markdown_error = str(e)
                if needs_ocr:
                    if mode == "fast":
                        skipped.append((i, "無可靠文字層（快速模式不做 OCR）"))
                        continue
                    report("CPU OCR")
                    why = ""
                    try:
                        zoom = min(300 / 72, OCR_MAX_SIDE / max(page.rect.width, page.rect.height, 1))
                        pix = page.get_pixmap(matrix=fitz.Matrix(zoom, zoom), alpha=False)
                        with Image.open(io.BytesIO(pix.tobytes("png"))) as im:
                            text, why = ocr_image_checked(im, lang=ocr_lang)
                    except Exception as e:
                        text, why = "", str(e)
                    method = "OCR"
                    if not text and mode == "vision" and not vision_disabled:
                        report("AI 視覺辨識")
                        try:
                            pix = page.get_pixmap(matrix=fitz.Matrix(2, 2), alpha=False)
                            text = vision_transcribe(pix.tobytes("png"))
                            method = "AI 視覺辨識"
                        except Exception as e:
                            why = str(e)
                            # 避免服務失效時每頁重複等待；後續仍可 CPU OCR。
                            vision_disabled = True
                    if not text:
                        skipped.append((i, why or "無可辨識文字"))
                        continue
                heads = toc_by_page.get(i, [])
                text = "\n".join([h for h in heads if h.lstrip("# ") not in text] + [text]).strip()
                if text:
                    blocks.append((text, f"第{i}頁" if method in ("文字層", "Markdown") else f"第{i}頁（{method}）"))
                report(f"{method}完成")
            except Exception as e:
                skipped.append((i, str(e)))
            finally:
                if page_progress:
                    page_progress(i, len(doc))
    if warn and (markdown_error or pymupdf4llm is None):
        warn("PyMuPDF4LLM 不可用，已改用 PyMuPDF 文字層。" + (markdown_error or ""))
    if skipped:
        fast_skips = [(i, why) for i, why in skipped if "快速模式" in why]
        other_skips = [(i, why) for i, why in skipped if "快速模式" not in why]
        parts_msg = []
        if other_skips:
            parts_msg.append("、".join(f"第{i}頁" for i, _ in other_skips)
                             + "是手寫、太模糊或沒有文字，故已略過。請在左側填入 AI 金鑰，並勾選「AI 視覺辨識」再匯入一次，或改用清楚的照片。")
        if fast_skips:
            parts_msg.append("、".join(f"第{i}頁" for i, _ in fast_skips) + "沒有可靠的文字層，快速模式不做 OCR，故已略過。")
        msg = "".join(parts_msg)
        if not blocks:
            raise ValueError(msg)
        if warn:
            warn(msg)
    if not blocks:
        raise ValueError("PDF 沒有可辨識的文字。")
    return blocks


def pdf_bytes_to_text(data, max_chars=3000):
    """取出 PDF 的文字層（給範例答案用）；掃描檔會回傳空字串"""
    if fitz is None:
        raise ValueError("PDF 讀取需要 PyMuPDF。")
    parts = []
    with fitz.open(stream=data, filetype="pdf") as doc:
        if doc.needs_pass:
            raise ValueError("這份 PDF 有密碼故無法開啟，請於 PDF 軟體解除密碼後上傳。")
        for page in doc:
            parts.append(page.get_text().strip())
            if sum(len(p) for p in parts) >= max_chars:
                break
    return "\n\n".join(p for p in parts if p)[:max_chars].strip()


def read_pptx(path):
    """讀 .pptx：優先用 python-pptx；套件缺少或讀取失敗時，改用內建的 zipfile 解析"""
    try:
        from pptx import Presentation
    except ImportError:
        return _read_pptx_zip(path)
    try:
        prs = Presentation(path)
    except Exception:
        return _read_pptx_zip(path)               # 檔案怪怪的時候，交給內建解析器處理並給出友善訊息
    slides = list(prs.slides)
    if len(slides) > 600:
        raise ValueError("檔案超過上限，請拆成幾個小檔再上傳。")

    def walk(shapes, title, body):
        for sh in shapes:
            if sh.shape_type == 6:                     # 群組
                title = walk(sh.shapes, title, body)
                continue
            if getattr(sh, "has_table", False) and sh.has_table:
                for row in sh.table.rows:
                    cells = [c.text.strip() for c in row.cells]
                    if any(cells):
                        body.append(" | ".join(cells))
                continue
            if not getattr(sh, "has_text_frame", False) or not sh.has_text_frame:
                continue
            lines = [p.text.strip() for p in sh.text_frame.paragraphs if p.text.strip()]
            if not lines:
                continue
            is_title = False
            try:
                is_title = sh.is_placeholder and sh.placeholder_format.type in (1, 3)   # TITLE / CENTER_TITLE
            except Exception:
                pass
            if is_title and not title:
                title = " ".join(lines)
            else:
                body.extend(lines)
        return title

    blocks = []
    for i, slide in enumerate(slides, 1):
        body = []
        title = walk(slide.shapes, "", body)
        notes = ""
        try:
            if slide.has_notes_slide:
                notes = slide.notes_slide.notes_text_frame.text.strip()
        except Exception:
            pass
        parts = []
        if title:
            parts.append("## " + title[:80])
        parts.extend(body)
        if notes:
            parts.append("（講者備註）" + " ".join(notes.split()))
        text = "\n".join(parts).strip()
        if text:
            blocks.append((text, f"第{i}張投影片"))
    if not blocks:
        raise ValueError("這份資料幾乎沒有文字。若為圖片簡報，請匯出成 PDF 再上傳。")
    return blocks


def read_docx(path):
    """讀 .docx：依標題樣式分段，段落與表格文字都收進來，位置記錄為所在章節"""
    try:
        import docx
    except ImportError as e:
        raise ValueError("缺少 python-docx 套件，請確認 requirements.txt 已安裝。") from e
    try:
        doc = docx.Document(path)
    except Exception as e:
        raise ValueError("這不是有效的 .docx 檔案（舊版 .doc 請先在 Word 另存成 .docx）。") from e
    from docx.table import Table
    from docx.text.paragraph import Paragraph
    blocks, cur_title, cur = [], "", []

    def flush():
        text = "\n".join(cur).strip()
        if text:
            loc = f"章節：{cur_title[:40]}" if cur_title else f"第{len(blocks) + 1}段"
            blocks.append(((f"## {cur_title[:80]}\n" if cur_title else "") + text, loc))

    for el in doc.element.body.iterchildren():
        tag = el.tag.rsplit("}", 1)[-1]
        if tag == "p":
            p = Paragraph(el, doc)
            t = p.text.strip()
            if not t:
                continue
            sname = (p.style.name if p.style is not None else "") or ""
            if sname.lower().startswith(("heading", "title")) or sname.startswith("標題"):
                flush()
                cur_title, cur = t, []
            else:
                cur.append(t)
        elif tag == "tbl":
            for row in Table(el, doc).rows:
                cells = []
                for c in row.cells:
                    ct = c.text.strip()
                    if ct and (not cells or cells[-1] != ct):      # 合併儲存格會重複出現同一段文字
                        cells.append(ct)
                if cells:
                    cur.append(" | ".join(cells))
    flush()
    if not blocks:
        raise ValueError("這份資料幾乎沒有文字。若為掃描或圖片檔，請另存成 PDF 後再上傳。")
    return blocks


def _read_pptx_zip(path):
    """讀 .pptx 的備用方法：每張投影片一個區塊，標題當標題、講者備註一併收進來（不需要額外套件）"""
    import zipfile
    import xml.etree.ElementTree as ET
    A = "{http://schemas.openxmlformats.org/drawingml/2006/main}"
    P = "{http://schemas.openxmlformats.org/presentationml/2006/main}"

    def paras(root):
        out = []
        for p in root.iter(A + "p"):
            t = "".join(x.text or "" for x in p.iter(A + "t")).strip()
            if t:
                out.append(t)
        return out

    def num(n):
        m = re.search(r"(\d+)\.xml$", n)
        return int(m.group(1)) if m else 0

    blocks = []
    try:
        zf = zipfile.ZipFile(path)
    except zipfile.BadZipFile as e:
        raise ValueError("這不是有效的 .pptx 檔案（舊版 .ppt 請先在 PowerPoint 另存成 .pptx）。") from e
    with zf:
        slides = sorted((n for n in zf.namelist() if re.fullmatch(r"ppt/slides/slide\d+\.xml", n)), key=num)
        if len(slides) > 600:
            raise ValueError("檔案超過上限，請拆成幾個小檔再上傳。")
        for n in slides:
            if zf.getinfo(n).file_size > 8 * 1024 * 1024:
                continue
            root = ET.fromstring(zf.read(n))
            title, body = "", []
            for sp in root.iter(P + "sp"):
                ph = sp.find(f".//{P}ph")
                lines = paras(sp)
                if not lines:
                    continue
                if ph is not None and ph.get("type") in ("title", "ctrTitle") and not title:
                    title = " ".join(lines)
                else:
                    body.extend(lines)
            for tb in root.iter(A + "tbl"):                       # 表格內文字也收進來
                for tr in tb.iter(A + "tr"):
                    cells = ["".join(x.text or "" for x in tc.iter(A + "t")).strip() for tc in tr.iter(A + "tc")]
                    if any(cells):
                        body.append(" | ".join(cells))
            notes_txt = []
            nn = f"ppt/notesSlides/notesSlide{num(n)}.xml"
            if nn in zf.namelist() and zf.getinfo(nn).file_size <= 8 * 1024 * 1024:
                notes_txt = [t for t in paras(ET.fromstring(zf.read(nn))) if not t.isdigit()]
            parts = []
            if title:
                parts.append("## " + title[:80])
            parts.extend(body)
            if notes_txt:
                parts.append("（講者備註）" + " ".join(notes_txt))
            text = "\n".join(parts).strip()
            if text:
                blocks.append((text, f"第{num(n)}張投影片"))
    if not blocks:
        raise ValueError("這份資料幾乎沒有文字。若為圖片簡報，請匯出成 PDF 再上傳。")
    return blocks


def read_image(path, use_vision=False, vision_model="qwen3-vl:4b"):
    if Image is None:
        raise ValueError("讀取圖片需要 Pillow，請執行：py -m pip install pillow")
    if use_vision:
        image_bytes = image_to_bytes(path)
        text = vision_transcribe(image_bytes)
        if not text.strip():
            raise ValueError("圖片中沒有辨識到文字，請換一張較清楚的照片。")
        return [(text.strip(), "圖片辨識（AI 視覺）")]

    with Image.open(path) as im:
        im.load()
        im = im.convert("RGB")
        text, why = ocr_image_checked(im)
    if not text:
        raise ValueError("這張圖片是手寫或太模糊故無法辨識。請在左側填入 AI 金鑰，並勾選「AI 視覺辨識」再匯入一次，或改用清楚的照片。")
    return [(text.strip(), "圖片 OCR（Tesseract）")]


AUDIO_EXT = (".mp3", ".m4a", ".wav", ".flac", ".ogg", ".aac", ".wma", ".mp4")
WHISPER_SIZES = ["tiny", "base", "small", "medium", "large-v3"]
WHISPER_LANGS = {"中文": "zh", "英文": "en", "自動偵測": ""}


def fmt_time(sec):
    sec = int(sec)
    return f"{sec // 3600:02d}:{sec % 3600 // 60:02d}:{sec % 60:02d}"


NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
WHISPER_PROC = []
WHISPER_CANCEL = threading.Event()
_WHISPER_PY = {}

WORKER_CODE = r"""
import sys, json

def send(**kw):
    sys.stdout.write("@@" + json.dumps(kw) + "\n")
    sys.stdout.flush()

def main():
    path, model_name, language = sys.argv[1], sys.argv[2], sys.argv[3]
    try:
        from faster_whisper import WhisperModel
    except ImportError:
        send(t="error", kind="nolib", msg="faster-whisper not installed")
        return 2
    send(t="loading")
    try:
        model = WhisperModel(model_name, device="cpu", compute_type="int8")
    except Exception as e:
        send(t="error", kind="model", msg=type(e).__name__ + ": " + str(e)[:300])
        return 3
    kw = {"beam_size": 5, "vad_filter": True}
    if language:
        kw["language"] = language
    if language == "zh":
        kw["initial_prompt"] = "以下是繁體中文的課堂內容。"
    try:
        segments, info = model.transcribe(path, **kw)
        total = getattr(info, "duration", 0) or 0
        send(t="info", total=total)
        for seg in segments:
            text = seg.text.strip()
            if text:
                send(t="seg", start=seg.start, end=seg.end, text=text, total=total)
    except Exception as e:
        send(t="error", kind="decode", msg=type(e).__name__ + ": " + str(e)[:300])
        return 4
    send(t="done")
    return 0

sys.exit(main())
"""


def run_quiet(args, timeout):
    try:
        return subprocess.run(args, capture_output=True, text=True, encoding="utf-8", errors="replace",
                              timeout=timeout, creationflags=NO_WINDOW)
    except (OSError, subprocess.SubprocessError):
        return None


def python_has_whisper(exe):
    r = run_quiet([exe, "-c", "import faster_whisper"], 90)
    return r is not None and r.returncode == 0


def launcher_python(ver):
    r = run_quiet(["py", f"-{ver}", "-c", "import sys; print(sys.executable)"], 20)
    if r is None or r.returncode != 0:
        return None
    lines = r.stdout.strip().splitlines()
    return lines[-1] if lines and os.path.isfile(lines[-1]) else None


def find_whisper_python(custom=""):
    custom = (custom or "").strip().strip('"')
    if custom in _WHISPER_PY:
        return _WHISPER_PY[custom]
    if custom:
        if not os.path.isfile(custom):
            raise ValueError(f"找不到你指定的 Python：{custom}")
        if not python_has_whisper(custom):
            raise ValueError("你指定的 Python 沒有安裝 faster-whisper。\n"
                             "請執行：<該 Python> -m pip install faster-whisper")
        found = custom
    else:
        found = None
        for c in [sys.executable] + [launcher_python(v) for v in ("3.12", "3.13", "3.11", "3.10")]:
            if c and python_has_whisper(c):
                found = c
                break
        if found is None:
            raise ValueError("找不到已安裝 faster-whisper 的 Python。\n"
                             "請先執行：py -3.12 -m pip install faster-whisper\n"
                             "（或在「Python 路徑」欄位填入已安裝它的 python.exe 路徑）")
    _WHISPER_PY[custom] = found
    return found


def segments_to_blocks(segs):
    blocks, buf, start, end, length = [], [], 0.0, 0.0, 0
    for s, e, t in segs:
        if not buf:
            start = s
        buf.append(t)
        end, length = e, length + len(t)
        if length >= CHUNK_SIZE:
            blocks.append(("\n".join(buf), f"{fmt_time(start)}–{fmt_time(end)}"))
            buf, length = [], 0
    if buf:
        blocks.append(("\n".join(buf), f"{fmt_time(start)}–{fmt_time(end)}"))
    return blocks


def read_audio(path, model_name="small", language="", progress=None, python_exe=""):
    py = find_whisper_python(python_exe)
    script = os.path.join(tempfile.gettempdir(), "note_quiz_whisper_worker.py")
    with open(script, "w", encoding="utf-8") as f:
        f.write(WORKER_CODE)
    env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONUTF8="1", HF_HUB_DISABLE_PROGRESS_BARS="1")
    model_name = (model_name or "small").strip()
    proc = subprocess.Popen([py, script, path, model_name, language], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env=env, creationflags=NO_WINDOW)
    WHISPER_PROC[:] = [proc]
    segs, err, tail = [], None, []
    try:
        for raw in proc.stdout:
            line = raw.decode("utf-8", errors="replace").rstrip()
            if not line.startswith("@@"):
                tail = (tail + [line[:300]])[-8:]
                continue
            try:
                m = json.loads(line[2:])
            except ValueError:
                continue
            if m.get("t") == "seg":
                segs.append((m["start"], m["end"], m["text"]))
                if progress and m.get("total"):
                    progress(min(100, int(m["end"] * 100 / m["total"])))
            elif m.get("t") == "error":
                err = m
    finally:
        proc.stdout.close()
        proc.wait()
        WHISPER_PROC.clear()
    if WHISPER_CANCEL.is_set():
        raise RuntimeError("已取消語音轉文字。")
    if err:
        kind, msg = err.get("kind"), err.get("msg", "")
        if kind == "nolib":
            raise ValueError("選到的 Python 沒有安裝 faster-whisper。")
        if kind == "model":
            raise RuntimeError(
                f"無法載入 Whisper 模型「{model_name}」。\n第一次使用需要連網下載模型；如果網路被中斷，"
                "請換個網路（例如手機熱點）再試，或先手動下載模型，再把資料夾路徑填進「模型」欄位。\n"
                f"（原始訊息：{msg}）")
        raise RuntimeError(f"無法解碼或辨識這個音檔：{msg}")
    if proc.returncode != 0 and not segs:
        raise RuntimeError(f"語音轉文字程序異常結束（代碼 {proc.returncode}）。\n" + "\n".join(tail))
    if not segs:
        raise ValueError("沒有辨識到任何語音內容。請確認錄音有聲音，或改選語言、換較大的模型。")
    return segments_to_blocks(segs)


def read_file(path, use_vision=False, vision_model="",
              whisper_model="small", whisper_lang="", progress=None, whisper_py="", warn=None, hint="", pdf_mode=None, pdf_progress=None, ocr_lang=OCR_LANG, page_progress=None):
    if not os.path.isfile(path):
        raise FileNotFoundError("找不到檔案。")
    if os.path.getsize(path) == 0:
        raise ValueError("這是空檔案。")
    ext = os.path.splitext(path)[1].lower()
    if ext in (".txt", ".md"):
        return "文字檔", read_txt(path)
    if ext == ".pdf":
        return "PDF", read_pdf(path, use_vision, vision_model, warn, pdf_progress, pdf_mode, ocr_lang, page_progress)
    if ext == ".pptx":
        return "簡報", read_pptx(path)
    if ext == ".docx":
        return "Word", read_docx(path)
    if ext in (".png", ".jpg", ".jpeg", ".bmp", ".tif", ".tiff", ".webp"):
        return "圖片", read_image(path, use_vision, vision_model)
    if ext in AUDIO_EXT:
        if get_cfg()["stt"] == "openai":
            return "錄音", read_audio_cloud(path, whisper_lang, hint, progress)
        return "錄音", read_audio(path, whisper_model, whisper_lang, progress, whisper_py)
    if ext == ".ppt":
        raise ValueError("此檔案格式不支援，請用 PowerPoint 另存成 .pptx。")
    if ext == ".doc":
        raise ValueError("此檔案格式不支援，請用 Word 另存成 .docx。")
    raise ValueError(f"不支援的檔案類型：{ext or '（無副檔名）'}")


def _check_public_url(url):
    """網站公開後，不能讓陌生人用它去抓主機內部或本機的網址"""
    if _secret("SINGLE_USER").lower() in ("1", "true", "yes"):
        return
    p = urlparse(url)
    if p.scheme not in ("http", "https") or not p.hostname:
        raise ValueError("只支援 http／https 網址。")
    try:
        infos = socket.getaddrinfo(p.hostname, p.port or (443 if p.scheme == "https" else 80), proto=socket.IPPROTO_TCP)
    except socket.gaierror as e:
        raise ValueError("找不到這個網址的主機。") from e
    for info in infos:
        if not ipaddress.ip_address(info[4][0]).is_global:
            raise ValueError("基於安全，不能抓取內部網路或本機位址。")


class _SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        _check_public_url(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def _fetch_dcard(url):
    """Dcard 文章：先試官方網頁用的 API（回傳 JSON，比解析網頁乾淨）；失敗就交給一般下載"""
    m = re.match(r"https?://(?:www\.)?dcard\.tw/f/[^/]+/p/(\d+)", url)
    if not m:
        raise ValueError("不是 Dcard 文章網址。")
    api = f"https://www.dcard.tw/service/api/v2/posts/{m.group(1)}"
    req = urllib.request.Request(api, headers={"User-Agent": "Mozilla/5.0 (NoteQuiz)", "Accept": "application/json"})
    with urllib.request.build_opener(_SafeRedirect).open(req, timeout=10) as resp:
        data = json.loads(resp.read(MAX_DOWNLOAD).decode("utf-8", errors="replace"))
    title, body = (data.get("title") or "").strip(), (data.get("content") or "").strip()
    if not body:
        raise ValueError("Dcard 回傳的內容是空的。")
    return title or "Dcard 文章", [(f"# {title}\n\n{body}" if title else body, url)]


WEB_BLOCKED_MSG = "此網站擋住自動下載，請把文章內容複製貼到 .txt 檔再上傳。"


def fetch_page(url):
    try:
        return _fetch_page_dispatch(url)
    except (urllib.error.URLError, TimeoutError, ConnectionError) as e:        # 含 HTTP 403／429 等被擋的情況
        raise ValueError(WEB_BLOCKED_MSG) from e


def _fetch_page_dispatch(url):
    host = urlparse(url).hostname or ""
    if not host.endswith("dcard.tw"):
        return _fetch_page_generic(url)
    _check_public_url(url)
    try:
        return _fetch_dcard(url)
    except Exception:
        pass
    try:
        return _fetch_page_generic(url)
    except Exception as e:
        raise ValueError(WEB_BLOCKED_MSG) from e


def _fetch_page_generic(url):
    _check_public_url(url)
    wm = re.match(r"https?://([a-z\-]+)\.wikipedia\.org/wiki/([^#?]+)", url)
    if wm:
        return _fetch_wikipedia(wm.group(1), unquote(wm.group(2)).replace("_", " "), url)
    hdr = {"User-Agent": "Mozilla/5.0 (NoteQuiz)"}
    if (urlparse(url).hostname or "").endswith("ptt.cc"):
        hdr["Cookie"] = "over18=1"                       # PTT 部分看板需要先按「已滿18歲」
    req = urllib.request.Request(url, headers=hdr)
    with urllib.request.build_opener(_SafeRedirect).open(req, timeout=10) as resp:
        ctype = resp.headers.get_content_type()
        charset = resp.headers.get_content_charset()
        data = resp.read(MAX_DOWNLOAD + 1)
    if len(data) > MAX_DOWNLOAD:
        raise ValueError("網頁超過 5 MB，已停止下載。")
    if ctype not in ("text/html", "application/xhtml+xml", "text/plain"):
        raise ValueError(f"這個網址不是網頁文字（類型：{ctype}）。")
    try:
        html = data.decode(charset or "utf-8", errors="replace")
    except LookupError:
        html = data.decode("utf-8", errors="replace")
    p = TextExtractor()
    p.feed(html)
    body = "\n".join(p.parts) if ctype != "text/plain" else html
    if not body.strip():
        raise ValueError("這個網頁沒有可抓取的文字（可能由 JavaScript 動態產生）。")
    return p.title or url, [(body, url)]


# ====================================================================== 資料庫
def now():
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


class Store:
    def __init__(self, path):
        self.memory_only = False
        try:
            self.db = sqlite3.connect(path, check_same_thread=False, timeout=30)
            self.db.row_factory = sqlite3.Row
            self.db.execute("PRAGMA foreign_keys=ON")
            self.db.executescript(SCHEMA)
            self._safe_migrate(path)
        except sqlite3.Error:
            self.memory_only = True
            self.db = sqlite3.connect(":memory:", check_same_thread=False)
            self.db.row_factory = sqlite3.Row
            self.db.executescript(SCHEMA)

    def _safe_migrate(self, path):
        if path != ":memory:" and os.path.isfile(path):
            backup = path + ".pre_notequiz_upgrade.bak"
            if not os.path.exists(backup):
                try:
                    dst = sqlite3.connect(backup)
                    self.db.backup(dst)
                    dst.close()
                except sqlite3.Error:
                    pass
        with self.db:
            # 課程分類安全遷移：舊資料保留並歸入「未分類」。
            self.db.execute("INSERT OR IGNORE INTO courses(course_name, created_at) VALUES(?,?)", ("未分類", now()))
            uncategorized = self.db.execute("SELECT course_id FROM courses WHERE course_name='未分類'").fetchone()[0]
            scols = {r[1] for r in self.db.execute("PRAGMA table_info(sources)")}
            if "course_id" not in scols:
                self.db.execute("ALTER TABLE sources ADD COLUMN course_id INTEGER")
            ncols0 = {r[1] for r in self.db.execute("PRAGMA table_info(notes)")}
            if "course_id" not in ncols0:
                self.db.execute("ALTER TABLE notes ADD COLUMN course_id INTEGER")
            ecols = {r[1] for r in self.db.execute("PRAGMA table_info(events)")}
            if "color" not in ecols:
                self.db.execute("ALTER TABLE events ADD COLUMN color TEXT DEFAULT ''")
            qcols0 = {r[1] for r in self.db.execute("PRAGMA table_info(questions)")}
            if "course_id" not in qcols0:
                self.db.execute("ALTER TABLE questions ADD COLUMN course_id INTEGER")
            self.db.execute("UPDATE sources SET course_id=? WHERE course_id IS NULL", (uncategorized,))
            self.db.execute("""UPDATE notes SET course_id=(SELECT s.course_id FROM chunks c JOIN sources s
                               ON s.source_id=c.source_id WHERE c.chunk_id=notes.chunk_id)
                               WHERE course_id IS NULL""")
            self.db.execute("""UPDATE questions SET course_id=(SELECT course_id FROM notes
                               WHERE notes.note_id=questions.note_id) WHERE course_id IS NULL""")
            qcols = {r[1] for r in self.db.execute("PRAGMA table_info(questions)")}
            if "question_type" not in qcols:
                self.db.execute("ALTER TABLE questions ADD COLUMN question_type TEXT DEFAULT '選擇題'")
            if "rubric" not in qcols:
                self.db.execute("ALTER TABLE questions ADD COLUMN rubric TEXT DEFAULT ''")
            ncols = {r[1] for r in self.db.execute("PRAGMA table_info(notes)")}
            if "custom_title" not in ncols:
                self.db.execute("ALTER TABLE notes ADD COLUMN custom_title TEXT DEFAULT ''")
            self.db.execute("""INSERT OR IGNORE INTO note_source_links(note_id,chunk_id,source_role,created_at)
                              SELECT note_id,chunk_id,'primary',? FROM notes WHERE chunk_id IS NOT NULL""", (now(),))
            self.db.execute("""INSERT OR IGNORE INTO review_schedule(note_id,due_at,interval_days,repetitions,ease_factor)
                              SELECT note_id,?,0,0,2.5 FROM notes""", (now(),))

    def courses(self):
        return self.db.execute("SELECT course_id, course_name FROM courses ORDER BY course_name COLLATE NOCASE").fetchall()

    def add_course(self, name):
        name = (name or "").strip()
        if not name:
            raise ValueError("課程名稱不可空白。")
        try:
            with self.db:
                self.db.execute("INSERT INTO courses(course_name, created_at) VALUES(?,?)", (name, now()))
        except sqlite3.IntegrityError as e:
            raise ValueError(f"已經有名為「{name}」的課程了，請換一個名稱。") from e

    def rename_course(self, course_id, name):
        name = (name or "").strip()
        if not name:
            raise ValueError("課程名稱不可空白。")
        try:
            with self.db:
                self.db.execute("UPDATE courses SET course_name=? WHERE course_id=?", (name, int(course_id)))
        except sqlite3.IntegrityError as e:
            raise ValueError(f"已經有名為「{name}」的課程了，請換一個名稱。") from e

    def assign_source_course(self, source_id, course_id):
        with self.db:
            self.db.execute("UPDATE sources SET course_id=? WHERE source_id=?", (int(course_id), int(source_id)))
            self.db.execute("""UPDATE notes SET course_id=? WHERE note_id IN
                               (SELECT DISTINCT l.note_id FROM note_source_links l JOIN chunks c
                                ON c.chunk_id=l.chunk_id WHERE c.source_id=?)""", (int(course_id), int(source_id)))
            self.db.execute("""UPDATE questions SET course_id=(SELECT course_id FROM notes
                               WHERE notes.note_id=questions.note_id) WHERE note_id IN
                               (SELECT DISTINCT l.note_id FROM note_source_links l JOIN chunks c
                                ON c.chunk_id=l.chunk_id WHERE c.source_id=?)""", (int(source_id),))

    def assign_note_course(self, note_id, course_id):
        with self.db:
            self.db.execute("UPDATE notes SET course_id=? WHERE note_id=?", (int(course_id), int(note_id)))
            self.db.execute("UPDATE questions SET course_id=? WHERE note_id=?", (int(course_id), int(note_id)))

    def course_name(self, course_id):
        row = self.db.execute("SELECT course_name FROM courses WHERE course_id=?", (course_id,)).fetchone()
        return row[0] if row else "未分類"

    def source_exists(self, name, kind):
        return self.db.execute("SELECT 1 FROM sources WHERE name=? AND kind=?", (name, kind)).fetchone() is not None

    def add_source(self, name, kind, chunks, course_id=None):
        with self.db:
            sid = self.db.execute("INSERT INTO sources(name,kind,added,course_id) VALUES(?,?,?,?)", (name, kind, now(), course_id)).lastrowid
            self.db.executemany("INSERT INTO chunks(source_id,text,location) VALUES(?,?,?)",
                                [(sid, t, l) for t, l in chunks])
        return sid

    def sources(self):
        return self.db.execute(
            "SELECT s.source_id, s.name, s.kind, s.course_id, COUNT(c.chunk_id) AS n FROM sources s "
            "LEFT JOIN chunks c ON c.source_id=s.source_id GROUP BY s.source_id ORDER BY s.source_id").fetchall()

    def delete_source(self, sid):
        with self.db:
            note_ids = [r[0] for r in self.db.execute(
                "SELECT DISTINCT note_id FROM note_source_links WHERE chunk_id IN "
                "(SELECT chunk_id FROM chunks WHERE source_id=?)", (sid,))]
            for nid in note_ids:
                remaining = self.db.execute(
                    "SELECT COUNT(*) FROM note_source_links l JOIN chunks c ON c.chunk_id=l.chunk_id "
                    "WHERE l.note_id=? AND c.source_id<>?", (nid, sid)).fetchone()[0]
                if remaining == 0:
                    self.db.execute("DELETE FROM attempts WHERE question_id IN (SELECT question_id FROM questions WHERE note_id=?)", (nid,))
                    self.db.execute("DELETE FROM wrong_answers WHERE note_id=?", (nid,))
                    self.db.execute("DELETE FROM questions WHERE note_id=?", (nid,))
                    self.db.execute("DELETE FROM review_schedule WHERE note_id=?", (nid,))
                    self.db.execute("DELETE FROM note_source_links WHERE note_id=?", (nid,))
                    self.db.execute("DELETE FROM notes WHERE note_id=?", (nid,))
                else:
                    replacement = self.db.execute(
                        "SELECT c.chunk_id FROM note_source_links l JOIN chunks c ON c.chunk_id=l.chunk_id "
                        "WHERE l.note_id=? AND c.source_id<>? ORDER BY l.link_id LIMIT 1", (nid, sid)).fetchone()
                    if replacement:
                        self.db.execute("UPDATE notes SET chunk_id=? WHERE note_id=?", (replacement[0], nid))
                    self.db.execute("DELETE FROM note_source_links WHERE note_id=? AND chunk_id IN "
                                    "(SELECT chunk_id FROM chunks WHERE source_id=?)", (nid, sid))
            self.db.execute("DELETE FROM note_source_links WHERE chunk_id IN (SELECT chunk_id FROM chunks WHERE source_id=?)", (sid,))
            self.db.execute("DELETE FROM chunks WHERE source_id=?", (sid,))
            self.db.execute("DELETE FROM source_raw WHERE source_id=?", (sid,))
            self.db.execute("DELETE FROM sources WHERE source_id=?", (sid,))

    def chunk_texts(self):
        return [r[0] for r in self.db.execute("SELECT text FROM chunks")]

    def chunk_rows(self, ids=None, only_new=False):
        sql = ("SELECT c.chunk_id, c.source_id, s.name, c.location, c.text FROM chunks c "
               "JOIN sources s ON s.source_id=c.source_id")
        where, args = [], ()
        if only_new:
            sql += " LEFT JOIN notes n ON n.chunk_id=c.chunk_id"
            where.append("n.note_id IS NULL")
        if ids is not None:
            ids = tuple(ids)
            where.append("c.source_id IN (%s)" % ",".join("?" * len(ids)))
            args = ids
        if where:
            sql += " WHERE " + " AND ".join(where)
        return [tuple(r) for r in self.db.execute(sql + " ORDER BY c.chunk_id", args)]

    def locations(self, sid):
        return [r[0] for r in self.db.execute(
            "SELECT location FROM chunks WHERE source_id=? ORDER BY chunk_id", (sid,))]

    @staticmethod
    def _scope(ids):
        if ids is None:
            return "1=1", ()
        ids = tuple(ids)
        return ("chunk_id IN (SELECT chunk_id FROM chunks WHERE source_id IN (%s))" % ",".join("?" * len(ids))), ids

    def count_notes(self, ids=None):
        cond, args = self._scope(ids)
        return self.db.execute(f"SELECT COUNT(*) FROM notes WHERE {cond}", args).fetchone()[0]

    def replace_notes(self, ids, rows):
        cond, args = self._scope(ids)
        with self.db:
            self.db.execute("DELETE FROM attempts WHERE question_id IN (SELECT question_id FROM questions "
                            f"WHERE note_id IN (SELECT note_id FROM notes WHERE {cond}))", args)
            self.db.execute(f"DELETE FROM questions WHERE note_id IN (SELECT note_id FROM notes WHERE {cond})", args)
            self.db.execute(f"DELETE FROM wrong_answers WHERE note_id IN (SELECT note_id FROM notes WHERE {cond})", args)
            old_ids = [r[0] for r in self.db.execute(f"SELECT note_id FROM notes WHERE {cond}", args)]
            if old_ids:
                marks = ",".join("?" * len(old_ids))
                self.db.execute(f"DELETE FROM note_source_links WHERE note_id IN ({marks})", old_ids)
                self.db.execute(f"DELETE FROM review_schedule WHERE note_id IN ({marks})", old_ids)
            self.db.execute(f"DELETE FROM notes WHERE {cond}", args)
            for cid, heading, content in rows:
                nid = self.db.execute("""INSERT INTO notes(chunk_id,heading,content,course_id)
                                     VALUES(?,?,?,(SELECT s.course_id FROM chunks c JOIN sources s
                                                   ON s.source_id=c.source_id WHERE c.chunk_id=?))""",
                                 (cid, heading, content, cid)).lastrowid
                self.db.execute("INSERT OR IGNORE INTO note_source_links(note_id,chunk_id,source_role,created_at) VALUES(?,?,?,?)", (nid, cid, "primary", now()))
                self.db.execute("INSERT OR IGNORE INTO review_schedule(note_id,due_at) VALUES(?,?)", (nid, now()))

    def add_notes(self, rows):
        with self.db:
            for cid, heading, content in rows:
                nid = self.db.execute("""INSERT INTO notes(chunk_id,heading,content,course_id)
                                     VALUES(?,?,?,(SELECT s.course_id FROM chunks c JOIN sources s
                                                   ON s.source_id=c.source_id WHERE c.chunk_id=?))""",
                                 (cid, heading, content, cid)).lastrowid
                self.db.execute("INSERT OR IGNORE INTO note_source_links(note_id,chunk_id,source_role,created_at) VALUES(?,?,?,?)", (nid, cid, "primary", now()))
                self.db.execute("INSERT OR IGNORE INTO review_schedule(note_id,due_at) VALUES(?,?)", (nid, now()))

    def update_note(self, nid, heading, content):
        with self.db:
            self.db.execute("UPDATE notes SET heading=?, content=? WHERE note_id=?", (heading, content, nid))

    def link_note_sources(self, nid, chunk_ids, role="support"):
        with self.db:
            self.db.executemany("INSERT OR IGNORE INTO note_source_links(note_id,chunk_id,source_role,created_at) VALUES(?,?,?,?)",
                                [(nid, int(cid), role, now()) for cid in chunk_ids])

    def note_sources(self, nid):
        return self.db.execute("SELECT s.source_id,s.name,s.kind,c.chunk_id,c.location,c.text,l.source_role "
                               "FROM note_source_links l JOIN chunks c ON c.chunk_id=l.chunk_id "
                               "JOIN sources s ON s.source_id=c.source_id WHERE l.note_id=? ORDER BY l.link_id", (nid,)).fetchall()

    def due_notes(self):
        return self.db.execute(self.NOTE_SQL + " JOIN review_schedule rs ON rs.note_id=n.note_id "
                               "WHERE rs.due_at<=? ORDER BY rs.due_at", (now(),)).fetchall()

    NOTE_SQL = ("SELECT n.note_id, n.heading, n.content, n.status, s.source_id AS src_id, "
                "s.name AS src_name, s.kind AS src_kind, n.course_id, "
                "c.location, c.text AS src_text FROM notes n JOIN chunks c ON n.chunk_id=c.chunk_id "
                "JOIN sources s ON c.source_id=s.source_id")

    def notes(self, status=None):
        if status:
            return self.db.execute(self.NOTE_SQL + " WHERE n.status=? ORDER BY n.note_id", (status,)).fetchall()
        return self.db.execute(self.NOTE_SQL + " ORDER BY n.note_id").fetchall()

    def note(self, nid):
        return self.db.execute(self.NOTE_SQL + " WHERE n.note_id=?", (nid,)).fetchone()

    def questions_of(self, nid):
        return self.db.execute("SELECT * FROM questions WHERE note_id=? ORDER BY question_id", (nid,)).fetchall()

    def add_question(self, nid, q):
        with self.db:
            self.db.execute("INSERT INTO questions(note_id,prompt,options,answer,explanation,question_type,rubric,course_id) VALUES(?,?,?,?,?,?,?,(SELECT course_id FROM notes WHERE note_id=?))",
                            (nid, q["prompt"], json.dumps(q.get("options", []), ensure_ascii=False), q.get("answer", ""),
                             q.get("explanation", ""), q.get("question_type", "選擇題"), q.get("rubric", ""), nid))

    def add_attempt(self, qid, nid, user, correct, conf, status):
        with self.db:
            self.db.execute("INSERT INTO attempts(question_id,user_answer,correct,confidence,ts) VALUES(?,?,?,?,?)",
                            (qid, user, int(correct), conf, now()))
            self.db.execute("UPDATE notes SET status=? WHERE note_id=?", (status, nid))
            if not correct:
                row = self.db.execute("SELECT answer,explanation FROM questions WHERE question_id=?", (qid,)).fetchone()
                attempt_id = self.db.execute("SELECT last_insert_rowid()").fetchone()[0]
                self.db.execute("INSERT INTO wrong_answers(attempt_id,question_id,note_id,user_answer,correct_answer,explanation,created_at) VALUES(?,?,?,?,?,?,?)",
                                (attempt_id, qid, nid, user, row[0] if row else "", row[1] if row else "", now()))
            rs = self.db.execute("SELECT interval_days,repetitions,ease_factor FROM review_schedule WHERE note_id=?", (nid,)).fetchone()
            interval, reps, ease = (float(rs[0]), int(rs[1]), float(rs[2])) if rs else (0.0, 0, 2.5)
            quality = 0 if not correct else (5 if conf == 0 else (3 if conf == 1 else 2))
            if quality < 3:
                reps, interval = 0, 1.0
            else:
                reps += 1
                interval = 1.0 if reps == 1 else (6.0 if reps == 2 else max(1.0, interval * ease))
                ease = max(1.3, ease + (0.1 - (5 - quality) * (0.08 + (5 - quality) * 0.02)))
            due = (datetime.now() + timedelta(days=interval)).strftime("%Y-%m-%d %H:%M:%S")
            self.db.execute("INSERT INTO review_schedule(note_id,due_at,interval_days,repetitions,ease_factor,last_review) VALUES(?,?,?,?,?,?) "
                            "ON CONFLICT(note_id) DO UPDATE SET due_at=excluded.due_at,interval_days=excluded.interval_days,"
                            "repetitions=excluded.repetitions,ease_factor=excluded.ease_factor,last_review=excluded.last_review",
                            (nid, due, interval, reps, ease, now()))

    def get_translations(self, keys):
        keys = list(dict.fromkeys(keys))
        out = {}
        for i in range(0, len(keys), 500):
            part = keys[i:i + 500]
            for r in self.db.execute("SELECT tkey,text FROM translations WHERE tkey IN (%s)" % ",".join("?" * len(part)), part):
                out[r[0]] = r[1]
        return out

    def put_translations(self, rows):
        with self.db:
            self.db.executemany("INSERT OR REPLACE INTO translations(tkey,target,text,created_at) VALUES(?,?,?,?)",
                                [(k, t, x, now()) for k, t, x in rows])

    def set_raw(self, source_id, raw_text):
        with self.db:
            self.db.execute("INSERT OR REPLACE INTO source_raw(source_id,raw_text) VALUES(?,?)", (int(source_id), raw_text))

    def get_raw(self, source_id):
        r = self.db.execute("SELECT raw_text FROM source_raw WHERE source_id=?", (int(source_id),)).fetchone()
        return r[0] if r else ""

    # ---- 使用者設定（筆記風格）
    STYLE_KEYS = ("note_rules", "note_example", "written_rules", "written_example")

    def get_style(self):
        out = {k: "" for k in self.STYLE_KEYS}
        for r in self.db.execute("SELECT key,value FROM settings WHERE key LIKE 'style.%'"):
            out[r[0][6:]] = r[1] or ""
        return out

    def set_style(self, d):
        with self.db:
            for k in self.STYLE_KEYS:
                self.db.execute("INSERT OR REPLACE INTO settings(key,value) VALUES(?,?)", ("style." + k, (d.get(k) or "").strip()))

    def get_setting(self, key, default=""):
        r = self.db.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
        return default if r is None or r[0] is None else r[0]

    def set_setting(self, key, value):
        with self.db:
            self.db.execute("INSERT OR REPLACE INTO settings(key,value) VALUES(?,?)", (key, str(value)))

    def learning_stats(self, course_id=None):
        sql = ("SELECT COUNT(*), COALESCE(SUM(a.correct),0) FROM attempts a "
               "JOIN questions q ON q.question_id=a.question_id")
        args = []
        if course_id is not None:
            sql += " WHERE q.course_id=?"
            args.append(int(course_id))
        n, ok = self.db.execute(sql, args).fetchone()
        return int(n), int(ok)

    # ---- 行事曆
    def add_event(self, ev, course_id=None):
        with self.db:
            self.db.execute("INSERT INTO events(title,start_at,end_at,all_day,location,description,kind,course_id,source,ukey,created_at,color)"
                            " VALUES(?,?,?,?,?,?,?,?,?,?,?,?)",
                            (ev["title"], ev["start"], ev.get("end", ""), int(bool(ev["all_day"])), ev.get("location", ""),
                             ev.get("description", ""), ev.get("kind", "事件"), course_id, "手動", uuid.uuid4().hex, now(),
                             ev.get("color", "")))

    def set_event_color(self, event_id, color):
        with self.db:
            self.db.execute("UPDATE events SET color=? WHERE event_id=?", (color_ok(color), int(event_id)))

    def event(self, eid):
        r = self.db.execute("SELECT * FROM events WHERE event_id=?", (int(eid),)).fetchone()
        return dict(r) if r else None

    def update_event(self, eid, ev, course_id=None):
        with self.db:
            self.db.execute("UPDATE events SET title=?,start_at=?,end_at=?,all_day=?,location=?,description=?,kind=?,course_id=?,color=?"
                            " WHERE event_id=?",
                            (ev["title"], ev["start"], ev.get("end", ""), int(bool(ev["all_day"])), ev.get("location", ""),
                             ev.get("description", ""), ev.get("kind", "事件"), course_id, color_ok(ev.get("color", "")), int(eid)))

    def delete_event(self, eid):
        with self.db:
            self.db.execute("DELETE FROM events WHERE event_id=?", (int(eid),))

    def events_between(self, d1, d2, course_id=None):
        sql = ("SELECT * FROM events WHERE substr(start_at,1,10)<=? AND "
               "substr(COALESCE(NULLIF(end_at,''),start_at),1,10)>=?")
        args = [d2, d1]
        if course_id is not None:
            sql += " AND course_id=?"
            args.append(int(course_id))
        rows = self.db.execute(sql + " ORDER BY start_at, event_id", args).fetchall()
        return [dict(r) for r in rows]

    def replace_imported(self, source, evs, course_id=None):
        with self.db:
            self.db.execute("DELETE FROM events WHERE source=?", (source,))
            for ev in evs:
                self.db.execute("INSERT OR REPLACE INTO events(title,start_at,end_at,all_day,location,description,kind,course_id,source,ukey,created_at)"
                                " VALUES(?,?,?,?,?,?,?,?,?,?,?)",
                                (ev["title"], ev["start"], ev.get("end", ""), int(bool(ev["all_day"])), ev.get("location", ""),
                                 ev.get("description", ""), "事件", course_id, source,
                                 f"{source}|{ev.get('uid', '')}|{ev['start']}", now()))
        return self.db.execute("SELECT COUNT(*) FROM events WHERE source=?", (source,)).fetchone()[0]

    def delete_imported(self, source):
        with self.db:
            self.db.execute("DELETE FROM events WHERE source=?", (source,))

    def imported_sources(self):
        return [(r[0], r[1], r[2], r[3]) for r in self.db.execute(
            "SELECT source, COUNT(*), MIN(substr(start_at,1,10)), MAX(substr(start_at,1,10)) FROM events "
            "WHERE source LIKE '匯入：%' GROUP BY source ORDER BY source")]

    def all_events(self, keyword="", source=None, limit=300):
        sql, args = "SELECT * FROM events WHERE 1=1", []
        if keyword.strip():
            sql += " AND (title LIKE ? OR location LIKE ? OR description LIKE ?)"
            args += [f"%{keyword.strip()}%"] * 3
        if source:
            sql += " AND source=?"
            args.append(source)
        return [dict(r) for r in self.db.execute(sql + " ORDER BY start_at, event_id LIMIT ?", args + [int(limit)]).fetchall()]

    def review_due_counts(self, d1, d2, course_id=None):
        sql = ("SELECT substr(rs.due_at,1,10) AS d, COUNT(*) FROM review_schedule rs JOIN notes n ON n.note_id=rs.note_id "
               "WHERE substr(rs.due_at,1,10) BETWEEN ? AND ?")
        args = [d1, d2]
        if course_id is not None:
            sql += " AND n.course_id=?"
            args.append(int(course_id))
        return {r[0]: r[1] for r in self.db.execute(sql + " GROUP BY d", args)}

    def review_due_notes(self, d1, d2, course_id=None):
        sql = ("SELECT n.note_id, n.heading, substr(rs.due_at,1,10) AS d FROM review_schedule rs JOIN notes n ON n.note_id=rs.note_id "
               "WHERE substr(rs.due_at,1,10) BETWEEN ? AND ?")
        args = [d1, d2]
        if course_id is not None:
            sql += " AND n.course_id=?"
            args.append(int(course_id))
        return [dict(r) for r in self.db.execute(sql + " ORDER BY d, n.note_id", args).fetchall()]

    def set_review_due(self, note_id, date_iso):
        with self.db:
            self.db.execute("UPDATE review_schedule SET due_at=? WHERE note_id=?", (f"{date_iso}T09:00:00", int(note_id)))

    def stats(self):
        d = {s: 0 for s in STATUS_ORDER}
        for r in self.db.execute("SELECT status, COUNT(*) FROM notes GROUP BY status"):
            d[r[0]] = r[1]
        return d


def db_backup_bytes(store):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "backup.db")
        dst = sqlite3.connect(p)
        try:
            store.db.backup(dst)
        finally:
            dst.close()
        with open(p, "rb") as f:
            return f.read()


def restore_db(store, target_path, data):
    """驗證上傳的檔案真的是本程式的資料庫，再取代目前的工作區"""
    if not data.startswith(b"SQLite format 3"):
        raise ValueError("這不是有效的備份檔（.db）。")
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "restore.db")
        with open(p, "wb") as f:
            f.write(data)
        try:
            c = sqlite3.connect(p)
            tables = {r[0] for r in c.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            ok = c.execute("PRAGMA integrity_check").fetchone()[0] == "ok"
            c.close()
        except sqlite3.Error as e:
            raise ValueError("備份檔已損毀或格式不正確。") from e
        if not ok or not {"sources", "chunks", "notes", "questions"} <= tables:
            raise ValueError("這份檔案不是 Note & Quiz 的備份，或已損毀。")
        if store.memory_only:
            raise ValueError("目前資料庫無法寫入磁碟，不能還原。")
        store.db.close()
        src = sqlite3.connect(p)
        dst = sqlite3.connect(target_path)
        try:
            src.backup(dst)                      # 用 SQLite 的備份功能整份取代，不會留下舊的暫存檔造成讀到舊資料
        finally:
            dst.close()
            src.close()
        for suffix in ("-wal", "-shm", "-journal"):
            if os.path.exists(target_path + suffix):
                try:
                    os.remove(target_path + suffix)
                except OSError:
                    pass


def count_rows(db):
    """(資料份數, 筆記則數, 題目數)"""
    def one(sql):
        try:
            return int(db.execute(sql).fetchone()[0])
        except sqlite3.Error:
            return 0
    return one("SELECT COUNT(*) FROM sources"), one("SELECT COUNT(*) FROM notes"), one("SELECT COUNT(*) FROM questions")


def inspect_backup(data):
    """不動目前資料，先看上傳的備份裡有多少東西"""
    if not data.startswith(b"SQLite format 3"):
        raise ValueError("這不是有效的備份檔（.db）。")
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "peek.db")
        with open(p, "wb") as f:
            f.write(data)
        c = sqlite3.connect(p)
        try:
            return count_rows(c)
        finally:
            c.close()




# ======================================================================
# Streamlit 介面
st.set_page_config(page_title="Note & Quiz｜筆記與測驗", page_icon="📚", layout="wide")

# 網站右上角「執行中」的小人圖示 → 換成讀書／上課相關的圖示（📖 ✏️ 🎓 📝 輪流出現）
STUDY_CSS = """<style>
[data-testid="stStatusWidgetRunningIcon"] svg{display:none !important}
[data-testid="stStatusWidgetRunningIcon"]::before{content:"📖";font-size:1.5rem;line-height:1.6rem;display:inline-block;
  animation:nq-study 2.4s steps(1,end) infinite}
@keyframes nq-study{0%{content:"📖"}25%{content:"✏️"}50%{content:"🎓"}75%{content:"📝"}}
/* 筆記設定區：加大行距、縮小說明文字、段落標題留白 */
[data-testid="stExpander"] [data-testid="stMarkdownContainer"] p{line-height:1.8}
[data-testid="stExpander"] [data-testid="stCaptionContainer"]{line-height:1.7;font-size:.86rem}
[data-testid="stExpander"] [data-testid="stVerticalBlockBorderWrapper"] h5{margin:0 0 .3rem;font-size:1.02rem}
[data-testid="stExpander"] [data-testid="stTabs"] [data-baseweb="tab-list"]{gap:.5rem;margin-bottom:.6rem}
[data-testid="stExpander"] [data-testid="stTabs"] button[role="tab"]{font-size:1rem;padding:.35rem .9rem}
</style>"""
st.markdown(STUDY_CSS, unsafe_allow_html=True)

SINGLE_USER = _secret("SINGLE_USER").lower() in ("1", "true", "yes")
DATA_DIR = _secret("NOTE_QUIZ_DATA") or os.path.join(os.path.expanduser("~"), ".note_quiz")


def password_gate():
    """（選用）在 secrets 設定 APP_PASSWORD，就只有知道密碼的人能進站"""
    pw = _secret("APP_PASSWORD")
    if not pw or st.session_state.get("authed"):
        return
    st.title("📚 Note & Quiz")
    with st.form("pw_form"):
        entered = st.text_input("請輸入網站密碼", type="password")
        go_pw = st.form_submit_button("進入", type="primary")
    if go_pw and entered:
        if hmac.compare_digest(entered.encode("utf-8"), pw.encode("utf-8")):
            st.session_state.authed = True
            st.rerun()
        st.error("密碼不正確。")
    st.stop()


def workspace_path():
    """每個『工作區代碼』有自己獨立的資料庫，不同人的筆記不會混在一起。"""
    if SINGLE_USER:
        return os.path.join(os.path.expanduser("~"), "note_quiz.db"), "本機單人模式"
    code = (st.session_state.get("ws") or st.query_params.get("ws") or "").strip()
    if len(code) < 6 or not re.fullmatch(r"[\w\-一-鿿]+", code):
        st.title("📚 Note & Quiz")
        st.markdown("### 先創一組屬於你的代碼")
        st.write("代碼就像你的**個人存檔**：筆記、題目、作答紀錄都存在這組代碼底下。"
                 "下次輸入同一組代碼，就能接續使用；不同代碼之間的資料互不相通。")
        st.write("第一次使用？按「🎲 幫我產生一組」，**把代碼記下來**（截圖或加入書籤都可以）。")
        st.button("🎲 幫我產生一組", on_click=lambda: st.session_state.update(ws_input=pysecrets.token_urlsafe(6)))
        with st.form("ws_form"):
            st.text_input("工作區代碼", key="ws_input", placeholder="例如：gold-fox-2931")
            st.caption("代碼至少使用 6 個字元（英文、數字、中文、- 或 _）。")
            go_ws = st.form_submit_button("進入", type="primary")
        if go_ws:
            val = (st.session_state.get("ws_input") or "").strip()
            if len(val) < 6 or not re.fullmatch(r"[\w\-一-鿿]+", val):
                st.error("代碼至少 6 個字元，且只能用英文、數字、中文、- 或 _。")
            else:
                st.session_state.ws = val
                st.query_params["ws"] = val
                st.rerun()
        st.stop()
    st.session_state.ws = code
    os.makedirs(DATA_DIR, exist_ok=True)
    return os.path.join(DATA_DIR, "ws_" + hashlib.sha256(code.encode("utf-8")).hexdigest()[:16] + ".db"), code


def get_store(path):
    cur = st.session_state.get("_store")
    if cur is None or cur[0] != path:
        if cur:
            try:
                cur[1].db.close()
            except sqlite3.Error:
                pass
        st.session_state["_store"] = (path, Store(path))
    return st.session_state["_store"][1]


password_gate()
DB_FILE, WS_NAME = workspace_path()
store = get_store(DB_FILE)


def course_options():
    return {r["course_name"]: int(r["course_id"]) for r in store.courses()}


def list_sources(course_id=None):
    sql = """SELECT s.source_id,s.name,s.kind,s.added,s.course_id,COUNT(c.chunk_id) AS chunk_count
             FROM sources s LEFT JOIN chunks c ON c.source_id=s.source_id"""
    args = ()
    if course_id is not None:
        sql += " WHERE s.course_id=?"
        args = (int(course_id),)
    return store.db.execute(sql + " GROUP BY s.source_id ORDER BY s.source_id DESC", args).fetchall()


def list_notes(course_id=None, status=None):
    sql = Store.NOTE_SQL
    clauses, args = [], []
    if course_id is not None:
        clauses.append("n.course_id=?")
        args.append(int(course_id))
    if status and status != "全部":
        clauses.append("n.status=?")
        args.append(status)
    if clauses:
        sql += " WHERE " + " AND ".join(clauses)
    return store.db.execute(sql + " ORDER BY n.note_id DESC", args).fetchall()


def ai_sidebar():
    """AI 設定：一個金鑰欄位就好（OpenAI 金鑰可同時用於文字、手寫辨識與語音轉文字）"""
    cfg0 = current_cfg()
    with st.sidebar.expander("🤖 AI 設定", expanded=not provider_ready(cfg0)):
        with st.form("api_key_form", border=False):
            st.text_input("API 金鑰（選填）", type="password", key="user_api_key",
                          placeholder="OpenAI 金鑰 sk-…（Claude 金鑰 sk-ant-… 也可）",
                          help="填 OpenAI 金鑰即可同時用於：手寫辨識、生成筆記、出題、修正逐字稿、翻譯與語音轉文字。")
            st.form_submit_button("套用金鑰")
        st.caption("🔒 所填金鑰於關掉網頁即消失。"
                   "沒填的話會使用本站提供的有次數上限的金鑰。")
        cfg = current_cfg()
        prov = cfg["provider"]
        if prov == "claude":
            st.text_input("Claude 模型", DEFAULT_MODELS["claude"], key="claude_model")
        elif prov == "ollama":
            st.text_input("Ollama 文字模型", DEFAULT_MODELS["ollama"], key="ollama_model")
            st.text_input("Ollama 視覺模型", DEFAULT_OLLAMA_VISION, key="ollama_vision")
        else:
            st.text_input("OpenAI 模型", _secret("OPENAI_MODEL") or DEFAULT_MODELS["openai"], key="openai_model",
                          help="模型名稱會更新；若出現「找不到模型」，請到 OpenAI 官方文件查最新名稱後貼上。")
        st.selectbox("語音轉文字工具", list(STT_PROVIDERS), format_func=STT_PROVIDERS.get, key="stt_provider",
                     help="雲端：OpenAI Whisper，需要 OpenAI 金鑰。本機：只有在自己的電腦執行時才能用。")
        cfg = current_cfg()
        ok_text = provider_ready(cfg)
        ok_stt = cfg["stt"] == "local" or bool(cfg["keys"]["openai"][0])
        st.caption(f"{'✅' if ok_text else '⚠️'} 文字／手寫辨識：{PROVIDERS[cfg['provider']].split('（')[0]}"
                   + ("" if ok_text else "（尚未設定金鑰，會改用離線功能）"))
        st.caption(f"{'✅' if ok_stt else '⚠️'} 錄音轉文字：{'本機' if cfg['stt'] == 'local' else 'OpenAI Whisper'}"
                   + ("" if ok_stt else "（需要 OpenAI 金鑰）"))
        if any(v[1] for v in cfg["keys"].values()):
            st.caption(f"本站金鑰已用 {cfg['counter']['n']}/{cfg['cap']} 次")


QUIZ_KEYS = ("quiz_items", "quiz_index", "quiz_score", "quiz_gradable", "quiz_submitted", "quiz_correct", "quiz_last_answer")


def quiz_save():
    """測驗進度存進資料庫；測驗做完（沒有題目了）就清掉"""
    items = st.session_state.get("quiz_items") or []
    if not items:
        store.set_setting("quiz_resume", "")
        return
    store.set_setting("quiz_resume", json.dumps({k: st.session_state.get(k) for k in QUIZ_KEYS}, ensure_ascii=False))


def quiz_restore():
    raw = store.get_setting("quiz_resume", "")
    if not raw:
        return
    try:
        d = json.loads(raw)
        if not d.get("quiz_items") or int(d.get("quiz_index", 0)) >= len(d["quiz_items"]):
            return
        for k in QUIZ_KEYS:
            if k in d and d[k] is not None:
                st.session_state[k] = d[k]
        st.session_state["quiz_notice"] = "已接續上次沒做完的測驗。"
    except (ValueError, TypeError):
        pass


def backup_ago_text():
    raw = store.get_setting("last_backup", "")
    try:
        days = (datetime.now().date() - datetime.strptime(raw[:10], "%Y-%m-%d").date()).days
    except ValueError:
        return "尚未備份"
    return "上次備份：今天" if days <= 0 else f"上次備份：{days} 天前"


def _mark_backup():
    store.set_setting("last_backup", datetime.now().strftime("%Y-%m-%d %H:%M:%S"))


def leave_warning():
    """每次離開本站前，由瀏覽器跳出確認（文字是瀏覽器固定的，無法自訂）"""
    html = """<script>
    const w = window.parent;
    if (!w.__nqLeave) {
      w.__nqLeave = true;
      w.addEventListener('beforeunload', function (e) { e.preventDefault(); e.returnValue = ''; });
    }
    </script>"""
    if hasattr(st, "iframe"):                       # 新版 Streamlit：components.html 已被 st.iframe 取代
        st.iframe(html, height=1)
    else:
        components.html(html, height=0)


def backup_panel():
    """資料備份與儲存（原本在設定分頁，移到側邊欄）"""
    if not SINGLE_USER:
        st.warning("免費主機的硬碟不是永久的：網站重新部署、閒置休眠或重啟後，資料可能消失。請定期下載備份，需要時再還原。")
    n_src, n_note, n_q = count_rows(store.db)
    st.caption(f"目前工作區（所有課程）：{n_src} 份資料、{n_note} 則筆記、{n_q} 題。")
    if not (n_src or n_note or n_q):
        st.warning("目前工作區是空的，這時下載的備份也會是空的。若資料不見了，請在下方還原之前的備份。")
    try:
        data = db_backup_bytes(store)
        kw = dict(label="⬇️ 下載工作區備份（.db）", data=data, file_name=f"note_quiz_backup_{datetime.now():%Y%m%d_%H%M}.db",
                  mime="application/octet-stream")
        st.download_button(on_click=_mark_backup, **kw)
    except Exception as e:
        st.error(f"無法建立備份：{e}")
    up = st.file_uploader("還原備份（會取代目前工作區的全部資料）", type=["db", "sqlite", "sqlite3"], key="restore_up")
    if up is not None:
        try:
            b_src, b_note, b_q = inspect_backup(up.getvalue())
            st.caption(f"這份備份裡有：{b_src} 份資料、{b_note} 則筆記、{b_q} 題。")
            if not (b_src or b_note or b_q):
                st.warning("這份備份是空的，還原後只會得到空白工作區。")
        except Exception as e:
            st.error(str(e))
        if st.button("還原這份備份"):
            try:
                restore_db(store, DB_FILE, up.getvalue())
                st.session_state.pop("_store", None)
                st.session_state["restore_ok"] = True
                st.session_state["_restore_pick"] = True
                st.rerun()
            except Exception as e:
                st.error(str(e))
    if st.session_state.pop("restore_ok", False):
        st.success(f"已還原：現在有 {n_src} 份資料、{n_note} 則筆記、{n_q} 題。" +
                   ("" if n_src else "（還原後仍然是空的，請確認選的是正確的備份檔。）"))
    if not SINGLE_USER:
        st.divider()
        if st.button("切換工作區"):
            st.session_state.pop("ws", None)
            st.session_state.pop("_store", None)
            st.query_params.clear()
            st.rerun()
        if st.checkbox("我確定要永久刪除這個工作區的所有資料"):
            if st.button("刪除工作區"):
                try:
                    store.db.close()
                except sqlite3.Error:
                    pass
                for suffix in ("", ".pre_notequiz_upgrade.bak"):
                    try:
                        os.remove(DB_FILE + suffix)
                    except OSError:
                        pass
                for k in ("ws", "_store"):
                    st.session_state.pop(k, None)
                st.query_params.clear()
                st.rerun()


def sidebar():
    st.sidebar.title("📑 Note & Quiz")
    if not SINGLE_USER:
        st.sidebar.write(f"工作區：{WS_NAME}")
    ai_sidebar()
    courses = course_options()
    pending = st.session_state.pop("_pick_course", None)      # 建立／改名後要切換的課程（必須在選單建立之前設定）
    if pending and pending in courses:
        st.session_state["selected_course"] = pending
    if st.session_state.pop("_restore_pick", False):      # 還原後自動切到資料最多的課程，免得看到的是空課程
        best = store.db.execute("SELECT c.course_name FROM courses c LEFT JOIN sources s ON s.course_id=c.course_id "
                                "GROUP BY c.course_id ORDER BY COUNT(s.source_id) DESC, c.course_name LIMIT 1").fetchone()
        if best:
            st.session_state["selected_course"] = best[0]
    selected = st.sidebar.selectbox("目前課程", list(courses), key="selected_course")
    with st.sidebar.expander("管理課程"):
        with st.form("add_course_form", border=False):
            name = st.text_input("新增課程名稱", key="new_course_name")
            go_add_course = st.form_submit_button("＋ 建立課程")
        if go_add_course:
            try:
                store.add_course(name)
                st.session_state["_pick_course"] = name.strip()
                st.rerun()
            except Exception as e:
                st.error(str(e))
        with st.form("rename_course_form", border=False):
            renamed = st.text_input("重新命名目前課程", value=selected, key="rename_course_name")
            go_rename_course = st.form_submit_button("儲存課程名稱")
        if go_rename_course:
            try:
                store.rename_course(courses[selected], renamed)
                st.session_state["_pick_course"] = renamed.strip()
                st.rerun()
            except Exception as e:
                st.error(str(e))
    with st.sidebar.expander("行事曆"):
        d0 = today_tw()
        upcoming = store.events_between(d0.isoformat(), (d0 + timedelta(days=30)).isoformat())
        st.caption(f"今天待複習的筆記：{len(store.due_notes())} 則")
        for e in upcoming[:5]:
            st.write(f"**{e['start_at'][5:10]}** {e['title']}")
        if not upcoming:
            st.caption("未來 30 天沒有事件。")
        st.caption("完整行事曆、匯入匯出請到上方「🗓️行事曆」分頁。")
    st.sidebar.caption(backup_ago_text())
    with st.sidebar.expander("資料備份與儲存"):
        backup_panel()
    st.sidebar.divider()
    st.sidebar.metric("本課程資料", len(list_sources(courses[selected])))
    st.sidebar.metric("本課程筆記", len(list_notes(courses[selected])))
    _t = count_rows(store.db)
    st.sidebar.caption(f"全部課程合計：{_t[0]} 份資料、{_t[1]} 則筆記")
    return courses[selected]


course_id = sidebar()
st.markdown("# **AI Note & Quiz**")
leave_warning()


def _ai_service_name():
    p = current_cfg().get("provider")
    return {"openai": "OpenAI", "claude": "Anthropic"}.get(p, "OpenAI 或 Anthropic")


def _welcome_pages():
    return [
        ("歡迎使用 AI Note & Quiz", "花 1 分鐘看一下怎麼用吧"),
        ("先設定側邊欄", "1. 架設 AI 功能\n2. 選或新增一門課程"),
        ("匯入資料", "到「📥 資料匯入」，按「＋ 上傳」。可以放 PDF、簡報、圖片、錄音或網頁連結。\n\n確認歸檔的課程後，按「解析並預覽」，再確認匯入。"),
        ("生成筆記", "到「📝 筆記」按「生成筆記」。每則筆記都標了來源頁碼，可以回原文核對。\n\n"
                 "「⚙️ 筆記設定」可以指定筆記格式或範例，也可以勾選不需要整理的內容。"),
        ("測驗與行事曆", "在「🧠 測驗」選單元作答，並標記有沒有把握。有把握卻答錯的，筆記會變紅燈，優先複習。\n\n"
                   "「🗓️ 行事曆」可以匯入學校行事曆（.ics），把考試和複習日放在同一張月曆。"),
        ("使用前提醒", "請注意：\n\n"
                   f"- 你上傳的內容會送到 AI 服務（{_ai_service_name()}）處理。為避免資訊遭不當利用，請勿上傳個人敏感資料。\n"
                   "- 擁有工作區代碼的人，即得看見你的資料。\n"
                   "- 本站的資料不一定永久保存，請定期於側邊欄下載備份。\n"
                   "- AI 整理的內容可能有誤，請搭配並參照原文。"),
    ]


@st.dialog("使用說明", width="large")
def welcome_dialog():
    pages = _welcome_pages()
    pg = min(max(int(st.session_state.get("welcome_pg", 0)), 0), len(pages) - 1)
    title, body = pages[pg]
    st.caption(f"第 {pg + 1} 頁 / 共 {len(pages)} 頁")
    st.markdown(f"### {title}")
    st.markdown(body)
    last = pg == len(pages) - 1
    if last:
        hide = st.checkbox("不再顯示這個視窗", key="welcome_hide")
    b1, b2, _b = st.columns([1, 1, 3])
    if pg > 0 and b1.button("上一頁", key="welcome_prev"):
        st.session_state["welcome_pg"] = pg - 1
        st.rerun(scope="fragment")
    if not last:
        if b2.button("下一頁", type="primary", key="welcome_next"):
            st.session_state["welcome_pg"] = pg + 1
            st.rerun(scope="fragment")
    elif b2.button("開始使用", type="primary", key="welcome_go"):
        if hide:
            store.set_setting("pref.hide_welcome", "1")
        st.rerun()


if (store.get_setting("pref.hide_welcome", "0") != "1" and not st.session_state.get("welcome_shown")
        and st.query_params.get("seen") != "1"):
    st.session_state["welcome_shown"] = True
    st.query_params["seen"] = "1"
    st.session_state["welcome_pg"] = 0
    welcome_dialog()

GUIDE_MD = (
    "1. **📥 資料匯入**：按「＋ 上傳」選擇檔案、貼上網頁連結或用關鍵字搜尋；資料會先放進「匯入欄」，在那裡選歸檔課程（也可以直接新增課程）、要不要用 AI，再按「解析並預覽」，再確認匯入。\n"
    "2. **📝 筆記**：按「生成筆記」（有 AI 用 AI，沒有就用離線摘要；格式與不整理的內容在「筆記設定」），在「筆記管理」可逐則或依資料彙整檢視、編輯、查看原始來源、翻譯英文。\n"
    "3. **🧠 測驗**：先選要測的單元，再開始作答；每題標記信心程度，答錯會更新筆記狀態並排定複習。\n"
    "4. **🗂️ 課程歸檔**：把資料移到其他課程。\n"
    "5. **🗓️ 行事曆**：記錄考試與作業、顯示複習提醒，可匯入／匯出 Google、Apple、Samsung 行事曆（.ics）。\n"
    "6. **⚙️ 設定**：AI 連線狀態與測試、學習統計、預設值、匯出筆記。資料備份在左側欄「資料備份與儲存」。\n\n"
    "筆記狀態標記：🔴 需加強　🟡 待確認　🟢 已掌握　⚪ 未練習")


try:
    from streamlit_flow import streamlit_flow
    from streamlit_flow.elements import StreamlitFlowNode, StreamlitFlowEdge
    from streamlit_flow.state import StreamlitFlowState
    from streamlit_flow.layouts import ManualLayout
    HAS_FLOW = True
except Exception:        # 沒裝這個套件時，心智圖改用靜態圖
    HAS_FLOW = False
    ManualLayout = None

MM_DEPTHS = ["只看大標", "大標＋小標", "全部（含每則筆記標題）"]
MM_MAX = {"3 個": 3, "5 個": 5, "8 個": 8, "全部顯示": None}
MM_LAYOUTS = ["雙邊展開", "由左到右", "由上到下"]
MM_FILL = {"需加強": "#ffcdd2", "待確認": "#fff3c4", "未練習": "#eeeeee", "已掌握": "#c8e6c9"}


def note_label(n):
    return f"{dot(n['status'])} #{n['note_id']}｜{n['heading']}｜{n['status']}"


def build_heading_tree(notes, depth_lbl, root_label, multi_doc, max_children=None):
    """由筆記的標題階層建立心智圖：根 →（資料）→ 大標 → 小標 →（每則筆記標題）。不呼叫 AI。
    回傳 (節點清單, {章節節點 id: [底下的筆記]})"""
    max_sec = {"只看大標": 1, "大標＋小標": 2}.get(depth_lbl, 99)
    with_notes = depth_lbl.startswith("全部")
    nodes = [{"id": "root", "parent": None, "kind": "root", "plain": root_label, "label": root_label, "fill": "#e3f2fd"}]
    index = {"root": nodes[0]}
    sec_notes = {}

    def ensure(parent, key, text, kind):
        nid = "s" + hashlib.sha1(f"{parent}/{key}".encode()).hexdigest()[:10]
        if nid not in index:
            node = {"id": nid, "parent": parent, "kind": kind, "plain": text,
                    "label": (text[:40] + "…") if len(text) > 40 else text, "fill": "#ffffff"}
            index[nid] = node
            nodes.append(node)
        return nid

    for n in sorted(notes, key=lambda r: r["note_id"]):
        if n["heading"].startswith(OVERVIEW_TAG):
            continue
        loc = n["location"] or ""
        path = loc.split(LOC_SEP, 1)[1] if LOC_SEP in loc else ""
        parts = [p.strip() for p in path.split(PATH_SEP) if p.strip() and head_text_ok(p)]
        chain = ["root"]
        if multi_doc:
            chain.append(ensure("root", f"doc{n['src_id']}", n["src_name"], "doc"))
        for p in parts[:max_sec]:
            chain.append(ensure(chain[-1], p, p, "sec"))
        for c in chain:
            sec_notes.setdefault(c, []).append(n)
        if with_notes:
            nid = f"n{n['note_id']}"
            title = n["heading"]
            node = {"id": nid, "parent": chain[-1], "kind": "note", "note_id": int(n["note_id"]), "plain": title,
                    "label": f"{dot(n['status'])} {title}", "fill": MM_FILL.get(n["status"], "#ffffff"), "status": n["status"]}
            index[nid] = node
            nodes.append(node)
    for node in nodes:                       # 章節／資料節點的顏色＝底下最需要加強的狀態
        if node["kind"] in ("sec", "doc"):
            sts = {x["status"] for x in sec_notes.get(node["id"], [])}
            worst = next((st_ for st_ in STATUS_ORDER if st_ in sts), None)
            node["fill"] = MM_FILL.get(worst, "#ffffff")
            node["status"] = worst or ""
            node["label"] = f"{dot(worst) + ' ' if worst else ''}{node['label']}"
    if max_children:                           # 每個標題底下只留前幾個，其餘收成「…另 N 項」
        kids = {}
        for node in nodes:
            kids.setdefault(node["parent"], []).append(node)
        drop = set()
        for node in list(nodes):
            if node["kind"] not in ("sec", "doc"):
                continue
            ch = kids.get(node["id"], [])
            if len(ch) <= max_children:
                continue
            hidden = ch[max_children:]
            hidden_notes, todo = [], list(hidden)
            while todo:
                h = todo.pop()
                drop.add(h["id"])
                if h["kind"] != "note":
                    hidden_notes.extend(sec_notes.get(h["id"], []))
                else:
                    hidden_notes.append(next(n for n in notes if int(n["note_id"]) == h["note_id"]))
                todo.extend(kids.get(h["id"], []))
            seen_ids, uniq = set(), []
            for n in hidden_notes:
                if int(n["note_id"]) not in seen_ids:
                    seen_ids.add(int(n["note_id"]))
                    uniq.append(n)
            mid = "m" + hashlib.sha1(f"more/{node['id']}".encode()).hexdigest()[:10]
            nodes.append({"id": mid, "parent": node["id"], "kind": "more", "plain": f"…另 {len(hidden)} 項",
                          "label": f"…另 {len(hidden)} 項", "fill": "#ffffff"})
            sec_notes[mid] = uniq
        nodes = [x for x in nodes if x["id"] not in drop]
    return nodes, sec_notes


def mind_layout(nodes, mode):
    """自己算位置（不靠前端排版）。回傳 ({id: (x, y)}, {id: 'left'|'right'|'down'})"""
    kids = {}
    for n in nodes:
        kids.setdefault(n["parent"], []).append(n["id"])
    XS, YS = 250, 62

    def leaves(i):
        return 1 if not kids.get(i) else sum(leaves(k) for k in kids[i])

    def place(i, depth, top, out):
        """在 top 這個列位置開始，替 i 的子樹排版；回傳用掉的列數"""
        ks = kids.get(i, [])
        if not ks:
            out[i] = (depth, top)
            return 1
        used, ys = 0, []
        for k in ks:
            used += place(k, depth + 1, top + used, out)
            ys.append(out[k][1])
        out[i] = (depth, (min(ys) + max(ys)) / 2)
        return used

    pos, side = {}, {}
    root = "root"
    if mode.startswith("由上到下"):
        raw = {}
        place(root, 0, 0, raw)
        for i, (d, r) in raw.items():
            pos[i] = (r * 190, d * 120)
            side[i] = "down"
        return pos, side
    top_kids = kids.get(root, [])
    if mode.startswith("雙邊"):
        total, acc, right, left = sum(leaves(k) for k in top_kids), 0, [], []
        for k in top_kids:
            (right if acc < total / 2 else left).append(k)
            acc += leaves(k)
    else:
        right, left = list(top_kids), []
    pos[root], side[root] = (0, 0), "right"
    for group, sign in ((right, 1), (left, -1)):
        raw, row = {}, 0
        for k in group:
            row += place(k, 1, row, raw)
        if not raw:
            continue
        ys = [r for _d, r in raw.values()]
        mid = (min(ys) + max(ys)) / 2
        for i, (d, r) in raw.items():
            pos[i] = (sign * d * XS, (r - mid) * YS)
            side[i] = "right" if sign > 0 else "left"
    return pos, side


def mind_dot_headings(nodes):
    def esc(t):
        return t.replace("\\", "\\\\").replace('"', '\\"')
    lines = ["digraph G {", "rankdir=LR;", 'bgcolor="transparent";',
             'node [shape=box, style="rounded,filled", fontname="sans-serif", fontsize=11];']
    for x in nodes:
        lines.append(f'{x["id"]} [label="{esc(x["label"])}", fillcolor="{x["fill"]}"];')
        if x["parent"]:
            lines.append(f'{x["parent"]} -> {x["id"]};')
    lines.append("}")
    return "\n".join(lines)


def _text_on(fill):
    """背景色太深時改用白字"""
    try:
        r, g, b = int(fill[1:3], 16), int(fill[3:5], 16), int(fill[5:7], 16)
        return "#ffffff" if (0.299 * r + 0.587 * g + 0.114 * b) < 140 else "#212121"
    except (ValueError, IndexError, TypeError):
        return "#212121"


def _mm_border(selected):
    """被點選的節點：粗的桃紅外框＋光暈，一眼看得出來"""
    if selected:
        return {"border": "4px solid #d81b60", "boxShadow": "0 0 0 6px rgba(216,27,96,0.30), 0 6px 16px rgba(0,0,0,0.35)"}
    return {"border": "1.5px solid #607d8b", "boxShadow": "none"}


def mm_load_custom(key):
    try:
        d = json.loads(store.get_setting(key, "") or "{}")
    except ValueError:
        d = {}
    d.setdefault("nodes", [])
    d.setdefault("colors", {})
    return d


def mm_merge(tnodes, cust):
    """把使用者自己加的標題、改過的顏色疊到由筆記自動產生的樹上"""
    nodes = [dict(x) for x in tnodes]
    ids = {x["id"] for x in nodes}
    for c in cust["nodes"]:
        if c["parent"] in ids and c["id"] not in ids:
            nodes.append({"id": c["id"], "parent": c["parent"], "kind": "custom", "plain": c["label"],
                          "label": c["label"], "fill": "#ffffff"})
            ids.add(c["id"])
    for x in nodes:
        col = color_ok(cust["colors"].get(x["id"]))
        if col:
            x["fill"] = col
    return nodes


def mm_descendants(nodes, nid):
    kids = {}
    for x in nodes:
        kids.setdefault(x["parent"], []).append(x["id"])
    out, todo = [], [nid]
    while todo:
        i = todo.pop()
        out.append(i)
        todo.extend(kids.get(i, []))
    return out


@st.dialog("🧠 心智圖", width="large")
def mind_dialog(tnodes, sec_notes, scope_notes, sig, pos_key, layout_lbl, goto, custom_key):
    """心智圖大視窗：左邊畫布（可拖曳、縮放），右邊側邊欄看逐則筆記、編輯標題與顏色"""
    if st.session_state.pop("_mm_close", False):      # 按了「到逐則筆記檢視」→ 關掉視窗，回到主畫面
        st.rerun()
    big = True
    if big:
        st.markdown("<style>div:has(> section[role=dialog]){width:97vw !important;max-width:97vw !important}"
                    "section[role=dialog]{width:100% !important;max-width:100% !important}</style>",
                    unsafe_allow_html=True)
    canvas_h = 600 if big else 520
    cust = mm_load_custom(custom_key)
    nodes = mm_merge(tnodes, cust)
    sig2 = hashlib.sha1((sig + "|" + "|".join(f"{x['id']}{x['fill']}" for x in nodes)).encode()).hexdigest()[:12]
    skey = f"mmstate_{sig2}"
    selected_id = None
    new_state = None
    if big:
        c_left, c_right = st.columns([5, 2])
    else:
        c_left = c_right = st.container()
    with c_left:
        st.caption("點節點看筆記、改顏色或加標題。"
                   "顏色預設：🔴 需加強、🟡 待確認、⚪ 未練習、🟢 已掌握。")
        if HAS_FLOW:
            try:
                saved = json.loads(store.get_setting(pos_key, "{}"))
            except ValueError:
                saved = {}
            auto_pos, side_of = mind_layout(nodes, layout_lbl)
            f_nodes, f_edges = [], []
            hl_id = st.session_state.get("mm_sel")
            for x in nodes:
                pos = tuple(saved[x["id"]]) if x["id"] in saved else auto_pos[x["id"]]
                src_p, tgt_p = {"right": ("right", "left"), "left": ("left", "right"),
                                "down": ("bottom", "top")}[side_of.get(x["id"], "right")]
                f_nodes.append(StreamlitFlowNode(
                    x["id"], pos, {"content": x["label"]}, "default", src_p, tgt_p, selectable=True,
                    style={"backgroundColor": x["fill"], "borderRadius": "10px",
                           "width": 170, "fontSize": "12px", "whiteSpace": "normal", "textAlign": "center",
                           "color": _text_on(x["fill"]), **_mm_border(x["id"] == hl_id),
                           "fontWeight": "700" if x["kind"] in ("root", "doc") else "400"}))
                if x["parent"]:
                    f_edges.append(StreamlitFlowEdge(f"e-{x['parent']}-{x['id']}", x["parent"], x["id"], edge_type="default"))
            if skey not in st.session_state:
                st.session_state[skey] = StreamlitFlowState(f_nodes, f_edges)
                st.session_state[f"mm_hl_{skey}"] = hl_id
            new_state = streamlit_flow(f"mmflow_{sig2}_{st.session_state.get('mm_reset_n', 0)}_{int(big)}", st.session_state[skey],
                                       height=canvas_h, fit_view=True, layout=ManualLayout(), get_node_on_click=True,
                                       show_controls=True, show_minimap=len(nodes) > 40, allow_zoom=True,
                                       pan_on_drag=True, hide_watermark=True)
            st.session_state[skey] = new_state
            selected_id = new_state.selected_id
            if selected_id and selected_id != st.session_state.get(f"mm_hl_{skey}"):
                # 點到新的節點：把它的外框加粗、加光暈，其他節點還原，再重畫一次
                for nd in new_state.nodes:
                    nd.style = {**(nd.style or {}), **_mm_border(nd.id == selected_id)}
                st.session_state[skey] = StreamlitFlowState(new_state.nodes, new_state.edges, selected_id)
                st.session_state[f"mm_hl_{skey}"] = selected_id
                st.session_state["mm_sel"] = selected_id
                st.rerun(scope="fragment")
            s1, s2, _s = st.columns([1, 1, 2])
            if s1.button("💾 儲存目前版面", key="mm_save_pos", help="記住你拖曳後的位置，下次打開直接用"):
                store.set_setting(pos_key, json.dumps({nd.id: [nd.position["x"], nd.position["y"]] for nd in new_state.nodes}))
                st.toast("已儲存版面", icon="💾")
            if s2.button("↺ 重新自動排版", key="mm_reset_pos"):
                store.set_setting(pos_key, "{}")
                st.session_state.pop(skey, None)
                st.session_state["mm_reset_n"] = st.session_state.get("mm_reset_n", 0) + 1
                st.rerun(scope="fragment")
        else:
            st.graphviz_chart(mind_dot_headings(nodes))
            selected_id = st.selectbox("查看哪個節點", [x["id"] for x in nodes],
                                       format_func=lambda i: next(x["plain"] for x in nodes if x["id"] == i), key="mm_fallback_sel")

    # 在側邊欄輸入文字時畫面會重跑，前端傳回的選取會被清掉，所以自己記住目前選的節點
    if selected_id:
        st.session_state["mm_sel"] = selected_id
    else:
        keep = st.session_state.get("mm_sel")
        if keep and any(x["id"] == keep for x in nodes):
            selected_id = keep

    def _remember_positions():
        """改動前先記住目前拖曳後的位置，改完才不會跑版"""
        if new_state is not None:
            store.set_setting(pos_key, json.dumps({nd.id: [nd.position["x"], nd.position["y"]] for nd in new_state.nodes}))

    def _save_cust():
        store.set_setting(custom_key, json.dumps(cust, ensure_ascii=False))

    with c_right:
        panel = st.container(height=canvas_h, border=True) if big else st.container(border=True)
        with panel:
            sel = next((x for x in nodes if x["id"] == selected_id), None) if selected_id else None
            if sel is None:
                st.markdown("##### 側邊欄")
                st.caption("點左邊的節點，這裡會顯示它底下的逐則筆記，並提供編輯工具。" if selected_id is None
                           else "（這個節點已不存在，請重新點選）")
            else:
                st.markdown(f"##### {sel['plain']}")
                if st.button("✖ 取消選取", key=f"mm_unsel_{sel['id']}"):
                    st.session_state.pop("mm_sel", None)
                    st.session_state[skey] = StreamlitFlowState(f_nodes, f_edges) if HAS_FLOW else None
                    st.rerun(scope="fragment")
                # ---- 逐項筆記
                if sel["kind"] == "note":
                    lst = [n for n in scope_notes if int(n["note_id"]) == sel.get("note_id")]
                else:
                    lst = sec_notes.get(sel["id"], [])
                if lst:
                    st.caption(f"底下共 {len(lst)} 則筆記")
                    labels = {f"{dot(n['status'])} {n['heading']}": int(n["note_id"]) for n in lst}
                    pick = st.selectbox("逐則筆記", list(labels), key=f"mm_np_{sel['id']}")
                    nid_ = labels[pick]
                    cur = store.note(nid_)
                    if cur:
                        st.caption(f"{cur['status']}｜來源：{cur['src_name']}｜位置：{cur['location']}")
                        with st.container(height=220 if big else None):
                            st.markdown(cur["content"])
                        with st.expander("✏️ 編輯這則筆記"):
                            nh = st.text_input("標題", cur["heading"], key=f"mm_nh_{nid_}")
                            nc = st.text_area("內容（Markdown）", cur["content"], height=200, key=f"mm_nc_{nid_}")
                            if st.button("儲存筆記", key=f"mm_ns_{nid_}", type="primary"):
                                if nh.strip() and nc.strip():
                                    store.update_note(nid_, nh.strip(), nc.strip())
                                    pass
                                    st.toast("已儲存筆記", icon="✅")
                                    st.rerun(scope="fragment")
                                else:
                                    st.error("標題與內容不可空白。")
                        st.button("📖 到逐則筆記檢視", key=f"mm_go_{sel['id']}_{nid_}", type="primary",
                                  on_click=lambda i=nid_: (goto(i), st.session_state.update(_mm_close=True)))
                else:
                    st.caption("這個節點底下沒有筆記（可能是你自己新增的標題）。")
                st.divider()
                # ---- 編輯工具：新增標題、調整顏色
                st.markdown("**編輯工具**")
                with st.form(f"mm_add_form_{sel['id']}", border=False):
                    new_t = st.text_input("新增子標題", key=f"mm_nt_{sel['id']}", placeholder="輸入標題後按「新增」")
                    go_mm_add = st.form_submit_button("＋ 新增到這個節點下面")
                if go_mm_add:
                    if new_t.strip():
                        store.set_setting(pos_key, "{}")      # 多了節點，整張圖重新排版才不會重疊
                        cust["nodes"].append({"id": "c" + uuid.uuid4().hex[:10], "parent": sel["id"], "label": new_t.strip()[:60]})
                        _save_cust()
                        pass
                        st.rerun(scope="fragment")
                    else:
                        st.warning("請先輸入標題。")
                cur_col = color_ok(cust["colors"].get(sel["id"])) or color_ok(sel["fill"]) or "#ffffff"
                pc = st.color_picker("節點顏色", value=cur_col, key=f"mm_col_{sel['id']}_{cur_col}")
                whole = st.checkbox("連同底下所有節點", key=f"mm_whole_{sel['id']}")
                k1, k2 = st.columns(2)
                if k1.button("套用顏色", key=f"mm_cap_{sel['id']}"):
                    _remember_positions()
                    for i in (mm_descendants(nodes, sel["id"]) if whole else [sel["id"]]):
                        cust["colors"][i] = pc
                    _save_cust()
                    pass
                    st.rerun(scope="fragment")
                if k2.button("還原預設", key=f"mm_cre_{sel['id']}"):
                    _remember_positions()
                    for i in (mm_descendants(nodes, sel["id"]) if whole else [sel["id"]]):
                        cust["colors"].pop(i, None)
                    _save_cust()
                    pass
                    st.rerun(scope="fragment")
                if sel["kind"] == "custom":
                    if st.button("🗑 刪除這個自訂標題（含底下的）", key=f"mm_del_{sel['id']}"):
                        store.set_setting(pos_key, "{}")
                        gone = set(mm_descendants(nodes, sel["id"]))
                        cust["nodes"] = [c for c in cust["nodes"] if c["id"] not in gone]
                        for i in gone:
                            cust["colors"].pop(i, None)
                        _save_cust()
                        st.session_state["mm_sel"] = sel["parent"]
                        st.rerun(scope="fragment")


def flash(msg, icon="✅"):
    """按下按鈕後要 st.rerun() 的動作：訊息存起來，下一次畫面更新時用 toast 立刻顯示"""
    st.session_state["_flash"] = (msg, icon)


if "_flash" in st.session_state:
    _fm, _fi = st.session_state.pop("_flash")
    st.toast(_fm, icon=_fi)


def pref_bool(key, default=True):
    return store.get_setting("pref." + key, "1" if default else "0") == "1"


def show_translation(text, key, label, target="繁體中文", in_dialog=False):
    """已有譯文就直接顯示；沒有就顯示翻譯按鈕（譯文會快取，不會重複花錢）"""
    cached = store.get_translations([_tkey(target, text)]).get(_tkey(target, text))
    if cached:
        st.markdown(f"**🌐 {target}翻譯**")
        st.markdown(cached)
        return
    if st.button(label, key=key):
        cfg = current_cfg()
        if not provider_ready(cfg):
            st.warning("翻譯需要 AI，請先在側邊欄「AI 設定」填入金鑰。")
            return
        try:
            with st.spinner("翻譯中…"):
                out, errs = translate_texts(store, [text], target)
            if not out[0]:
                st.error(errs[0] if errs else "翻譯失敗，請稍後再試。")
                return
        except Exception as e:
            st.error(str(e))
            return
        st.rerun(scope="fragment") if in_dialog else st.rerun()


tab_import, tab_notes, tab_quiz, tab_archive, tab_calendar, tab_settings = st.tabs(
    ["📥 資料匯入", "📝 筆記", "🧠 測驗", "🗂️ 課程歸檔", "🗓️行事曆", "⚙️ 設定"])

# ---------------------------------------------------------------------- 資料匯入
SUPPORTED_EXT = {".txt", ".md", ".pdf", ".pptx", ".docx", ".png", ".jpg", ".jpeg", ".bmp", ".tif", ".tiff", ".webp"} | set(AUDIO_EXT)
VISION_EXT = {".pdf", ".png", ".jpg", ".jpeg", ".bmp", ".tif", ".tiff", ".webp"}
SUPPORT_TEXT = "文字（txt、md）、PDF、簡報（pptx）、Word（docx）、圖片（png、jpg、jpeg、bmp、tif、tiff、webp）、錄音（mp3、m4a、wav、flac、ogg、aac、wma、mp4）、網頁連結，或用關鍵字搜尋網頁。"


def import_queue():
    return st.session_state.setdefault("import_queue", [])


def add_to_queue(kind, name, data=None):
    st.session_state["_qid"] = st.session_state.get("_qid", 0) + 1
    import_queue().append({"id": st.session_state["_qid"], "kind": kind, "name": name, "data": data})


@st.dialog("＋ 上傳資料")
def upload_dialog():
    what = st.radio("你要上傳什麼？", ["檔案", "網頁連結", "關鍵字搜尋"], horizontal=True)
    if what == "檔案":
        files = st.file_uploader("選擇檔案（可多選）", accept_multiple_files=True, key="dlg_files")
        st.caption("支援：" + SUPPORT_TEXT + "。選好檔案就會自動加入匯入欄。")
        if files:                                       # 選好就直接加入，不必再按一次
            bad = []
            for f in files:
                if os.path.splitext(f.name)[1].lower() in SUPPORTED_EXT:
                    add_to_queue("file", f.name, f.getvalue())
                else:
                    bad.append(f.name)
            if bad:
                st.session_state["unsupported"] = bad
            flash("已加入匯入欄。接著先按「解析並預覽」，確認文字後再匯入。", "📥")
            st.rerun()
    elif what == "網頁連結":
        with st.form("dlg_url_form", border=False):
            url = st.text_input("網址", placeholder="https://example.com", key="dlg_url")
            go_url = st.form_submit_button("加入匯入欄", type="primary")
        if go_url and url.strip():
            u = url.strip()
            if "://" not in u:
                u = "https://" + u
            if not re.match(r"https?://\S+$", u):
                st.error("請輸入有效的網址（http:// 或 https:// 開頭）。")
            else:
                add_to_queue("url", u)
                flash("已加入匯入欄。接著先按「解析並預覽」，確認文字後再匯入。", "📥")
                st.rerun()
    else:
        with st.form("dlg_kw_form", border=False):
            kw = st.text_input("輸入關鍵字", placeholder="例如：罪刑法定原則", key="dlg_kw")
            pick_extra = st.multiselect("額外搜尋社群網站（選填）", list(SEARCH_SITES), default=[], key="dlg_kw_extra",
                                        help="預設只搜尋一般網頁。想另外找 PTT、Vocus、Dcard、Medium 的文章再勾選；"
                                             "每多搜一個網站，被搜尋引擎限流的機率就越高。")
            go_kw = st.form_submit_button("🔍 搜尋")
        if go_kw and kw.strip():
            for k in [k for k in st.session_state if str(k).startswith("sr_")]:
                del st.session_state[k]
            with st.spinner("搜尋中…"):
                res, notes = web_search(kw, ("一般網頁",) + tuple(pick_extra))
            st.session_state["search_res"] = (kw, res, notes)
        found = st.session_state.get("search_res")
        if found:
            _kw, res, notes = found
            for n in notes:
                st.caption("⚠️ " + n)
            if not res:
                st.info("沒有找到結果，換個關鍵字試試。")
            picked = []
            for i, r in enumerate(res):
                if st.checkbox(r["title"], key=f"sr_{i}"):
                    picked.append(r)
                st.caption(f"{r['src']}｜{r['url']}" + (f"\n\n{r['snippet']}" if r["snippet"] else ""))
            if res:
                st.caption("網路資料的正確性請自己判斷。")
            if st.button("加入匯入欄", type="primary", disabled=not picked, key="sr_add"):
                for r in picked:
                    add_to_queue("url", r["url"])
                st.session_state.pop("search_res", None)
                st.rerun()


@st.dialog("⚠️ 不支援的檔案")
def unsupported_dialog(names):
    st.error("下列檔案的格式目前不支援，沒有加入匯入欄：")
    for n in names:
        st.write(f"- {n}")
    if any(str(n).lower().endswith(".ppt") for n in names):
        st.info("此檔案格式不支援，請用 PowerPoint 另存成 .pptx。")
    if any(str(n).lower().endswith(".doc") for n in names):
        st.info("舊版 .doc 不支援，請用 Word 另存成 .docx。")
    st.caption("支援的格式：" + SUPPORT_TEXT)
    if st.button("知道了", type="primary"):
        st.rerun()


with tab_import:
    bad_files = st.session_state.pop("unsupported", None)
    if bad_files:
        unsupported_dialog(bad_files)
    cfg = current_cfg()
    ai_ok = provider_ready(cfg)
    st.markdown("### 匯入新資料")
    if st.button("＋ 上傳", type="primary"):
        upload_dialog()
    st.caption("按「＋ 上傳」加入資料，先解析並預覽，再確認匯入。")

    st.markdown("##### 匯入欄")
    queue = import_queue()
    courses_all = course_options()
    course_names = list(courses_all)
    cur_course_name = store.course_name(course_id)
    NEW_COURSE = "＋ 新增課程…"

    def resolve_course(item_id):
        sel = st.session_state.get(f"q_course_{item_id}", cur_course_name)
        if sel != NEW_COURSE:
            return courses_all.get(sel, course_id)
        nm = (st.session_state.get(f"q_newc_{item_id}") or "").strip()
        if not nm:
            raise ValueError("歸檔選了「＋ 新增課程…」，但還沒輸入新課程名稱。")
        for r in store.courses():
            if r["course_name"] == nm:
                return int(r["course_id"])
        store.add_course(nm)
        return next(int(r["course_id"]) for r in store.courses() if r["course_name"] == nm)

    if not queue:
        st.info("請先上傳資料")
    else:
        head = st.columns([4, 2, 2, 2, 1])
        for col, txt in zip(head, ["資料名稱.副檔名", "歸檔＞", "文件辨識＞", "AI修正語音轉文字＞", ""]):
            col.markdown(f"**{txt}**")
        for it in list(queue):
            ext = os.path.splitext(it["name"])[1].lower() if it["kind"] == "file" else ""
            row = st.columns([4, 2, 2, 2, 1])
            row[0].write(("🔗 " if it["kind"] == "url" else "📄 ") + (it["name"] if len(it["name"]) <= 60 else it["name"][:57] + "…"))
            pick_c = row[1].selectbox("歸檔", course_names + [NEW_COURSE],
                                      index=course_names.index(cur_course_name) if cur_course_name in course_names else 0,
                                      key=f"q_course_{it['id']}", label_visibility="collapsed")
            if pick_c == NEW_COURSE:
                row[1].text_input("新課程名稱", key=f"q_newc_{it['id']}", placeholder="輸入新課程名稱",
                                  label_visibility="collapsed")
            if ext == ".pdf":
                modes = ["auto", "fast"] + (["vision"] if ai_ok else [])
                row[2].selectbox("PDF 解析模式", modes, key=f"q_pdf_{it['id']}",
                    format_func=lambda m: {"auto": "自動（CPU OCR）", "fast": "快速（文字層）", "vision": "AI 視覺辨識"}[m],
                    label_visibility="collapsed")
                row[2].selectbox("OCR 語言", [OCR_LANG, "eng", "deu+eng", "fra+eng", "chi_sim+eng"],
                    format_func=lambda l: {OCR_LANG: "繁中＋英文", "eng": "英文", "deu+eng": "德文＋英文", "fra+eng": "法文＋英文", "chi_sim+eng": "簡中＋英文"}[l],
                    key=f"q_ocr_{it['id']}", label_visibility="collapsed")
            elif ext in VISION_EXT:
                row[2].checkbox("AI 視覺辨識", value=ai_ok and pref_bool("vision", False), disabled=not ai_ok, key=f"q_vision_{it['id']}",
                                label_visibility="collapsed")
            else:
                row[2].caption("—")
            if ext in AUDIO_EXT:
                row[3].checkbox("AI 修正語音轉文字", value=ai_ok and pref_bool("fix"), disabled=not ai_ok, key=f"q_fix_{it['id']}",
                                label_visibility="collapsed")
            else:
                row[3].caption("—")
            if row[4].button("✕", key=f"q_del_{it['id']}", help="從匯入欄移除"):
                queue.remove(it)
                st.rerun()
    st.markdown("#### 完成匯入")
    if not queue:
        st.info("請先上傳資料")
    else:
        has_audio = any(os.path.splitext(i["name"])[1].lower() in AUDIO_EXT for i in queue if i["kind"] == "file")
        whisper_lang, hint, whisper_model, whisper_py = "自動偵測", "", "small", ""
        if has_audio:
            c1, c2 = st.columns(2)
            whisper_lang = c1.selectbox("錄音語言", list(WHISPER_LANGS), index=0)
            hint = c2.text_input("科目／專有名詞提示（選填，提高辨識與修正準確度）", placeholder="例如：刑法總則、構成要件")
            if cfg["stt"] == "local":
                whisper_model = st.selectbox("本機 Whisper 模型", WHISPER_SIZES, index=2)
                whisper_py = st.text_input("faster-whisper 所在 Python 路徑（可留空自動尋找）")
        if not ai_ok:
            st.warning("尚未設定 AI 金鑰：手寫辨識會改用 Tesseract，逐字稿不會被修正。請到左側「AI 設定」填入金鑰。")
        def preview_signature(it):
            qid = it["id"]
            return (st.session_state.get(f"q_pdf_{qid}", "auto"),
                    st.session_state.get(f"q_ocr_{qid}", OCR_LANG),
                    bool(st.session_state.get(f"q_vision_{qid}", False)),
                    ai_ok, cfg.get("stt"), whisper_lang, hint, whisper_model, whisper_py)

        st.info("先解析並預覽原始文字，再確認匯入。CPU 模式不使用生成式 AI；AI 視覺辨識與雲端語音辨識可能使用 API。")
        b1, b2 = st.columns(2)
        if b2.button("清空匯入欄"):
            st.session_state["import_queue"] = []
            st.rerun()
        if b1.button("解析並預覽", type="primary"):
            bar = st.progress(0, text="整體解析進度")
            file_bar = st.progress(0, text="目前檔案進度")
            status = st.empty()
            for i, it in enumerate(queue, 1):
                def update_file(fraction, label):
                    fraction = max(0.0, min(1.0, float(fraction)))
                    file_bar.progress(fraction, text=f"{it['name']}｜{label}")
                    bar.progress((i - 1 + fraction) / len(queue), text=f"整體解析進度（{i}/{len(queue)} 份）")
                it.pop("preview", None)
                it.pop("preview_error", None)
                temp_path, errors = None, []
                update_file(0, "準備解析")
                try:
                    if it["kind"] == "url":
                        title, blocks = fetch_page(it["name"])
                        kind, name = "網頁", title[:60]
                    else:
                        name = it["name"]
                        with tempfile.NamedTemporaryFile(delete=False, suffix=os.path.splitext(name)[1]) as tmp:
                            tmp.write(it["data"])
                            temp_path = tmp.name
                        use_v = bool(st.session_state.get(f"q_vision_{it['id']}", False) and ai_ok)
                        warns = []
                        kind, blocks = read_file(
                            temp_path, use_v, "", whisper_model, WHISPER_LANGS[whisper_lang],
                            progress=lambda p: update_file(float(p) / 100 * (0.6 if st.session_state.get(f"q_fix_{it['id']}", False) and ai_ok else 0.9), f"語音轉文字 {p}%"),
                            whisper_py=whisper_py, warn=warns.append, hint=hint,
                            pdf_mode=st.session_state.get(f"q_pdf_{it['id']}", "auto") if ai_ok else ("fast" if st.session_state.get(f"q_pdf_{it['id']}") == "fast" else "auto"),
                            pdf_progress=lambda msg, n=name: status.write(f"{n}：{msg}"),
                            page_progress=lambda d, t: update_file(0.9 * d / max(t, 1), f"已處理 {d}/{t} 頁（含略過頁）"),
                            ocr_lang=st.session_state.get(f"q_ocr_{it['id']}", OCR_LANG))
                        errors += [f"{name}：{w}" for w in warns]
                    if not any(t.strip() for t, loc in blocks):
                        raise ValueError("未擷取到文字，請調整辨識模式或 OCR 語言後重試。")
                    it["preview"] = {"kind": kind, "name": name, "blocks": blocks,
                                     "warnings": errors, "signature": preview_signature(it)}
                    update_file(1, "解析完成，等待確認")
                except Exception as e:
                    it["preview_error"] = str(e)
                finally:
                    if temp_path and os.path.exists(temp_path):
                        os.remove(temp_path)
                bar.progress(i / len(queue), text=f"已處理 {i}/{len(queue)} 份（含失敗）")
            st.rerun()

        ready = []
        for it in queue:
            if it.get("preview_error"):
                st.error(f"{it['name']}：{it['preview_error']}")
            pv = it.get("preview")
            if not pv:
                continue
            if pv["signature"] != preview_signature(it):
                st.warning(f"{it['name']}：解析設定已變更，請重新解析。")
                continue
            ready.append(it)
            with st.expander(f"文字預覽｜{it['name']}", expanded=True):
                text = "\n\n".join(f"【{loc}】\n{t}" for t, loc in pv["blocks"])
                st.caption(f"共 {len(text):,} 字元，{len(pv['blocks'])} 個文字區塊。以下為 AI 修正或分析前的文字。")
                for w in pv["warnings"]:
                    st.warning(w)
                st.text_area("解析原文", text, height=320, disabled=True,
                             key=f"preview_text_{it['id']}_{hash(text)}")
        if st.button("確認匯入已預覽資料", type="primary", disabled=not ready):
            bar = st.progress(0, text="整體匯入進度")
            file_bar = st.progress(0, text="目前檔案進度")
            status = st.empty()
            successes, errors = 0, []
            remaining = list(queue)
            for i, it in enumerate(ready, 1):
                def update_file(fraction, label):
                    file_bar.progress(fraction, text=f"{it['name']}｜{label}")
                    bar.progress((i - 1 + fraction) / len(ready))
                try:
                    pv = it["preview"]
                    kind, name, blocks = pv["kind"], pv["name"], list(pv["blocks"])
                    cid_target = resolve_course(it["id"])
                    update_file(0, "使用已預覽文字")
                    raw_text = ""
                    if kind == "錄音" and st.session_state.get(f"q_fix_{it['id']}", False) and ai_ok:
                        raw_text = "\n\n".join(f"【{loc}】\n{t}" for t, loc in blocks)
                        status.write(f"{name}：AI 修正逐字稿中…")
                        blocks, errs = ai_correct_blocks(blocks, hint,
                                                         progress=lambda d, t: update_file(0.6 + 0.3 * d / max(t, 1), f"AI 修正逐字稿 {d}/{t}"))
                        errors += [f"{name}：部分段落未能修正（{e}）" for e in errs]
                    update_file(0.9, "整理文字與儲存資料")
                    chunks = make_chunks(blocks)
                    if not chunks:
                        raise ValueError("這份資料幾乎沒有文字。若為圖片簡報，請匯出成 PDF 再上傳。")
                    if store.source_exists(name, kind):
                        raise ValueError("已匯入同名資料。")
                    sid = store.add_source(name, kind, chunks, cid_target)
                    if raw_text:
                        store.set_raw(sid, raw_text)
                    successes += 1
                    remaining.remove(it)
                    update_file(1, "匯入完成")
                except Exception as e:
                    errors.append(f"{it['name']}：{e}")
                bar.progress(i / len(ready))
            st.session_state["import_queue"] = remaining
            st.session_state["import_msgs"] = (successes, errors)
            st.rerun()
    if "import_msgs" in st.session_state:
        ok_n, errs = st.session_state.pop("import_msgs")
        st.success(f"成功匯入 {ok_n} 份資料。")
        for error in errs:
            st.warning(error)

    with st.expander("🌐 翻譯工具（先看懂外文資料再匯入）"):
        st.caption("貼上文字、選擇翻成的語言。譯文可以直接匯入成一份資料，再拿去生成筆記。")
        with st.form("free_translate_form", border=False):
            tgt_label = st.selectbox("翻譯成", list(TRANSLATE_LABELS) + [OTHER_LANG], key="free_translate_target")
            other_lang = st.text_input("語言名稱（選「其他語言」時填，例如：土耳其文）", key="free_translate_other")
            src_text = st.text_area("要翻譯的文字", height=160, key="free_translate_text")
            go_tr = st.form_submit_button("翻譯", type="primary")
        if go_tr and src_text.strip():
            tgt = other_lang.strip() if tgt_label == OTHER_LANG else TRANSLATE_LABELS[tgt_label]
            if not tgt:
                st.warning("請填入要翻成的語言名稱。")
            elif not provider_ready(current_cfg()):
                st.warning("翻譯需要 AI，請先在側邊欄「AI 設定」填入金鑰。")
            else:
                try:
                    with st.spinner("翻譯中…"):
                        out, errs = translate_texts(store, [src_text.strip()], tgt)
                    if out[0]:
                        st.session_state["free_tr_result"] = (src_text.strip(), out[0], tgt)
                    else:
                        st.session_state.pop("free_tr_result", None)
                        st.error("翻譯失敗：" + "；".join(errs))
                except Exception as e:
                    st.error(str(e))
        if "free_tr_result" in st.session_state:
            _src, _out, _tgt = st.session_state["free_tr_result"]
            st.markdown(f"**{_tgt}譯文**")
            st.markdown(_out)
            with st.form("free_tr_import_form", border=False):
                tr_name = st.text_input("匯入後的資料名稱", f"翻譯：{_src[:16].strip()}（{_tgt}）")
                go_tr_imp = st.form_submit_button("📥 把譯文匯入成資料", type="primary")
            if go_tr_imp:
                nm = tr_name.strip() or "翻譯文字"
                tr_chunks = make_chunks([(_out, "翻譯")])
                if not tr_chunks:
                    st.error("譯文幾乎沒有文字，無法匯入。")
                elif store.source_exists(nm, "翻譯"):
                    st.error("已經有同名的資料了，請換一個名稱。")
                else:
                    store.add_source(nm, "翻譯", tr_chunks, course_id)
                    st.session_state.pop("free_tr_result", None)
                    flash(f"已匯入「{nm}」，可到筆記頁生成筆記。")
                    st.rerun()

    st.markdown("#### 本課程已匯入資料")
    for src in list_sources(course_id):
        with st.expander(f"📄 {src['name']}｜{src['kind']}｜{src['chunk_count']} 個區塊"):
            st.caption(f"匯入時間：{src['added']}")
            sid = int(src["source_id"])
            raw = store.get_raw(sid)
            if raw and st.checkbox("查看修正前的原始逐字稿", key=f"raw_{sid}"):
                st.text_area("原始逐字稿（AI 修正前）", raw, height=240, key=f"rawtxt_{sid}")
            rows = store.chunk_rows([sid])
            sample = " ".join(r[4] for r in rows[:6])
            if rows and is_english(sample):
                st.caption("這份資料看起來是英文。")
                if st.button("🌐 翻譯整份資料為繁體中文", key=f"tr_src_{sid}"):
                    if not provider_ready(current_cfg()):
                        st.warning("翻譯需要 AI，請先在側邊欄「AI 設定」填入金鑰。")
                    else:
                        bar2 = st.progress(0)
                        try:
                            _out, errs = translate_texts(store, [r[4] for r in rows], "繁體中文",
                                                         progress=lambda d, t: bar2.progress(d / t))
                            for e in errs:
                                st.warning(e)
                            st.rerun()
                        except Exception as e:
                            st.error(str(e))
                tr = store.get_translations([_tkey("繁體中文", r[4]) for r in rows])
                if tr:
                    md = "\n\n".join(f"### {r[3]}\n\n{tr.get(_tkey('繁體中文', r[4]), '（尚未翻譯）')}\n\n> 原文：{r[4]}" for r in rows)
                    st.download_button("下載中英對照 Markdown", md, f"{src['name']}_translation.md",
                                       "text/markdown", key=f"dl_tr_{sid}")
            if st.button("刪除資料及其衍生筆記／題目", key=f"delete_source_{sid}"):
                store.delete_source(sid)
                st.rerun()


# ---------------------------------------------------------------------- 筆記
@st.dialog("✏️ 編輯筆記", width="large")
def edit_note_dialog(nid):
    note = store.note(nid)
    if not note:
        st.error("找不到這則筆記。")
        return
    with st.form("edit_note_form", border=False):
        h = st.text_input("標題", note["heading"])
        c = st.text_area("內容（Markdown）", note["content"], height=320)
        go_save_note = st.form_submit_button("儲存", type="primary")
    if go_save_note:
        if h.strip() and c.strip():
            store.update_note(nid, h.strip(), c.strip())
            flash("已儲存筆記")
            st.rerun()
        else:
            st.error("標題與內容不可空白。")


@st.dialog("📚 原始來源對照", width="large")
def source_dialog(nid):
    note = store.note(nid)
    items = store.note_sources(nid)
    st.caption(f"筆記：{note['heading']}　｜　共 {len(items)} 段來源")
    for item in items:
        with st.expander(f"{item['name']}｜{item['location']}", expanded=len(items) == 1):
            st.text(item["text"])
            if is_english(item["text"]):
                show_translation(item["text"], f"tr_src_{nid}_{item['chunk_id']}", "🌐 翻譯這段原文", in_dialog=True)


@st.dialog("➕ 新增非選題", width="large")
def question_dialog(nid):
    note = store.note(nid)
    st.caption(f"掛在筆記：{note['heading']}")
    with st.form("add_question_form", border=False):
        prompt = st.text_area("題目")
        answer = st.text_area("參考答案")
        rubric = st.text_area("評分指引")
        go_save_q = st.form_submit_button("儲存題目", type="primary")
    if go_save_q:
        if prompt.strip() and answer.strip():
            store.add_question(nid, {"prompt": prompt, "options": [], "answer": answer,
                                     "explanation": rubric, "question_type": "非選題", "rubric": rubric})
            flash("已新增題目")
            st.rerun()
        else:
            st.error("題目與答案不可空白。")


def note_buttons(nid, kp):
    """編輯／來源／新增題目：按下去馬上跳出視窗，不用往下捲動找內容"""
    b1, b2, b3 = st.columns(3)
    if b1.button("✏️ 編輯", key=f"{kp}_edit_{nid}"):
        edit_note_dialog(nid)
    if b2.button("📚 來源", key=f"{kp}_src_{nid}"):
        source_dialog(nid)
    if b3.button("➕ 非選題", key=f"{kp}_q_{nid}"):
        question_dialog(nid)


def doc_markdown(doc_notes):
    """把同一份資料的筆記彙整成一份文件（總覽放最前面，其餘依原文順序）"""
    first = doc_notes[0]
    out = [f"# {first['src_name']}\n"]
    ov = [n for n in doc_notes if n["heading"].startswith(OVERVIEW_TAG)]
    body = sorted([n for n in doc_notes if not n["heading"].startswith(OVERVIEW_TAG)], key=lambda r: r["note_id"])
    for n in ov:
        txt = re.sub(r"(?m)^(#{1,5}) ", lambda m: "#" + m.group(1) + " ", n["content"])
        out.append(f"## 總覽\n\n{txt}\n")
    cur_sec = None
    for n in body:
        sec = section_of(n["location"], 2)
        if sec != cur_sec:
            if sec:
                out.append(f"## {sec}\n")
            cur_sec = sec
        out.append(f"### {dot(n['status'])} {n['heading']}\n\n{n['content']}\n\n> {n['status']}｜來源：{n['location']}\n")
    return "\n".join(out)


with tab_notes:
    st.markdown("### 筆記")
    style_saved = store.get_style()
    sources = list_sources(course_id)
    cfg = current_cfg()
    ai_ok = provider_ready(cfg)

    def _use_note_as_example():
        nid = st.session_state.get("style_pick_note")
        row = store.note(nid) if nid else None
        if row:
            st.session_state["st_note_ex"] = f"標題：{row['heading']}\n{row['content']}"

    def _skip_items():
        try:
            v = json.loads(store.get_setting("pref.skip_custom", "[]"))
        except ValueError:
            v = []
        return [x for x in v if isinstance(x, dict) and x.get("id") and x.get("t")]

    def _save_skip_items(items):
        store.set_setting("pref.skip_custom", json.dumps(items, ensure_ascii=False))

    def _add_skip_item():
        t = (st.session_state.get("sk_new") or "").strip()[:60]
        if t:
            items = _skip_items()
            if all(x["t"] != t for x in items):
                items.append({"id": uuid.uuid4().hex[:8], "t": t, "on": True})
                _save_skip_items(items)
        st.session_state["sk_new"] = ""

    def _toggle_skip_item(item_id):
        items = _skip_items()
        for x in items:
            if x["id"] == item_id:
                x["on"] = bool(st.session_state.get(f"sk_c_{item_id}"))
        _save_skip_items(items)

    def _del_skip_item(item_id):
        _save_skip_items([x for x in _skip_items() if x["id"] != item_id])

    gen_box = st.container()                          # 「生成筆記」獨立一區，放在筆記設定上面
    with st.expander("⚙️ 筆記設定"):
        tab_style = st.container()

        # ---------------- 生成筆記
        with gen_box:
            st.markdown("#### ✨ 生成筆記")
            if not sources:
                st.info("請先匯入資料。")
            else:
                with st.container(border=True):
                    st.markdown("##### ① 選擇資料")
                    labels = {f"{x['name']}（{x['kind']}）｜{x['chunk_count']} 區塊": int(x["source_id"]) for x in sources}
                    selected = st.multiselect("生成範圍", list(labels), default=list(labels), label_visibility="collapsed")
                with st.container(border=True):
                    st.markdown("##### ② 生成選項")
                    use_ai = st.checkbox(f"使用 AI 生成筆記（{PROVIDERS[cfg['provider']].split('（')[0]}）", value=ai_ok,
                                         disabled=not ai_ok, help="取消勾選會改用離線摘要（品質較差、不需要金鑰）。")
                    if not ai_ok:
                        st.caption("未設 AI 金鑰，僅得離線摘要。")
                    translate_foreign = st.checkbox(
                        "翻譯外文資料：把英文等外語資料整理成繁體中文（專有名詞後面附原文）", value=True,
                        help="取消勾選：外語資料會用原文語言整理筆記，不翻譯。只對 AI 生成的筆記有效，離線摘要不會翻譯。")
                    mode = st.radio("生成方式", ["只生成尚未整理的區塊", "重新生成所選資料（會取代舊筆記、題目及作答紀錄）"])
                    st.caption("筆記格式、不整理的內容，請到下方「⚙️ 筆記設定」。")
                if st.button("✨ 生成筆記", type="primary"):
                    ids = [labels[x] for x in selected]
                    rows = store.chunk_rows(ids, only_new=mode.startswith("只生成"))
                    skip_abs, skip_refs = pref_bool("skip_abs", True), pref_bool("skip_refs", True)
                    n_all = len(rows)
                    skip_foot, skip_ack, skip_toc = pref_bool("skip_foot", True), pref_bool("skip_ack", True), pref_bool("skip_toc", True)
                    rows = [r for r in rows if not is_skipped_chunk(r[3], r[4], skip_abs, skip_refs, skip_foot, skip_ack, skip_toc)]
                    n_skipped = n_all - len(rows)
                    if not rows:
                        st.warning("沒有可生成的資料區塊" + (f"（有 {n_skipped} 塊是摘要／參考資料，已依設定略過）。" if n_skipped else "。"))
                    else:
                        bar, status = st.progress(0), st.empty()
                        freq = term_freq(store.chunk_texts())
                        outlines = {r[1]: build_outline(store.locations(r[1])) for r in rows}
                        errors, llm_ok = [], bool(use_ai and ai_ok)
                        if llm_ok and cfg["provider"] == "ollama":
                            try:
                                installed = ollama_models()
                                if not model_installed(cfg["ollama_model"], installed):
                                    raise RuntimeError(f"模型尚未安裝：{cfg['ollama_model']}；已安裝：{', '.join(installed) or '無'}")
                            except Exception as e:
                                llm_ok = False
                                errors.append(str(e))

                        style_now = dict(store.get_style(), skip_abs=skip_abs, skip_refs=skip_refs,
                                     skip_foot=skip_foot, skip_ack=skip_ack, skip_toc=skip_toc,
                                     skip_custom=[x["t"] for x in _skip_items() if x["on"]])

                        def make_note(row):
                            cid, sid, sname, loc, content = row
                            path = loc.split(LOC_SEP, 1)[1] if LOC_SEP in loc else ""
                            return ai_note(content, sname, path, outlines.get(sid, ""), style_now, translate_foreign)

                        ai_results = [None] * len(rows)
                        if llm_ok:
                            outs = parallel_map(make_note, rows,
                                                progress=lambda d, t: (bar.progress(d / t * 0.9), status.write(f"AI 生成筆記 {d}/{t}")))
                            for k, (ok, v) in enumerate(outs):
                                if ok:
                                    ai_results[k] = v
                                elif str(v) not in errors:
                                    errors.append(str(v))
                        output, by_source, llm_count = [], {}, 0
                        for k, (cid, sid, sname, loc, content) in enumerate(rows):
                            path = loc.split(LOC_SEP, 1)[1] if LOC_SEP in loc else ""
                            heading = path.split(PATH_SEP)[-1] if path else None
                            result = ai_results[k]
                            if result:
                                llm_count += 1
                            else:
                                result = summarize(content, freq, heading)
                            if result:
                                output.append((cid, result[0], result[1]))
                                by_source.setdefault(sid, []).append((cid, sname, path, result))
                        overview = []
                        if llm_count:
                            todo = [(sid, items) for sid, items in by_source.items() if len(items) >= 3]
                            status.write("AI 生成全文總覽…")
                            outs = parallel_map(
                                lambda a: ai_overview(a[1][0][1], outlines.get(a[0], ""),
                                                      [(p, r[0], r[1]) for _, _, p, r in a[1]], translate_foreign),
                                todo)
                            for (sid, items), (ok, v) in zip(todo, outs):
                                if ok and v:
                                    overview.append((items[0][0], v[0], v[1]))
                        bar.progress(1.0)
                        if output:
                            if mode.startswith("重新"):
                                store.replace_notes(ids, overview + output)
                            else:
                                store.add_notes(overview + output)
                            st.session_state["gen_msg"] = (f"完成：{len(output)} 則段落筆記（AI {llm_count}、離線 {len(output) - llm_count}）、"
                                                           f"{len(overview)} 則全文總覽。" + (f"（略過 {n_skipped} 塊摘要／參考資料）" if n_skipped else ""), errors[:3])
                            flash(f"筆記生成完成：{len(output)} 則", "✨")
                            st.rerun()
                        else:
                            st.warning("資料內容太短，無法生成筆記。")

        # ---------------- 筆記風格與排除
        with tab_style:
            st.markdown("##### ✍️ 筆記風格")
            st.caption("可自訂格式或範例，以讓 AI 於生成筆記和出題時套用。")
            with st.container(border=True):
                st.markdown("##### 一、筆記格式")
                n_rules = st.text_area("格式指令", style_saved["note_rules"], height=110, key="st_note_rules",
                                       placeholder="例如：\n- 標題用「一、」「（一）」編號\n- 每點先寫結論，再用「因為」說明理由\n- 法條與定義用粗體\n- 最後加一行「易錯：」")
                n_ex = st.text_area("範例筆記（貼上 1～3 則你自己寫的筆記，AI 會模仿版面與口吻）", style_saved["note_example"],
                                    height=200, key="st_note_ex")
                notes_for_ex = list_notes(course_id)
                if notes_for_ex:
                    ex_map = {f"#{n['note_id']}｜{n['heading']}": int(n["note_id"]) for n in notes_for_ex}
                    e1, e2 = st.columns([3, 1], vertical_alignment="bottom")
                    pick_lbl = e1.selectbox("或：把現有的某則筆記設為範例（可先在筆記管理編輯成你要的樣子）", list(ex_map))
                    st.session_state["style_pick_note"] = ex_map[pick_lbl]
                    e2.button("設為筆記範例", on_click=_use_note_as_example)
            with st.container(border=True):
                st.markdown("##### 二、不整理的內容")
                st.caption("勾選的內容，生成筆記時會略過。")
                sk1, sk2 = st.columns(2)
                sk3, sk4 = st.columns(2)
                sk5, _sk6 = st.columns(2)
                for _col, _key, _lbl in ((sk3, "foot", "不整理註腳（Footnotes）"), (sk4, "ack", "不整理致謝（Acknowledgements）"),
                                         (sk5, "toc", "不整理目錄（Table of Contents）")):
                    _col.checkbox(_lbl, value=pref_bool(f"skip_{_key}", True), key=f"sk_{_key}",
                                  on_change=lambda k=_key: store.set_setting(f"pref.skip_{k}", "1" if st.session_state[f"sk_{k}"] else "0"))
                sk1.checkbox("不整理摘要（Abstract）", value=pref_bool("skip_abs", True), key="sk_abs",
                             on_change=lambda: store.set_setting("pref.skip_abs", "1" if st.session_state["sk_abs"] else "0"))
                sk2.checkbox("不整理參考資料（References）", value=pref_bool("skip_refs", True), key="sk_refs",
                             on_change=lambda: store.set_setting("pref.skip_refs", "1" if st.session_state["sk_refs"] else "0"))
                items = _skip_items()
                if items:
                    st.markdown("**我新增的項目**")
                for x in items:
                    c1, c2 = st.columns([8, 1], vertical_alignment="center")
                    c1.checkbox(x["t"], value=bool(x["on"]), key=f"sk_c_{x['id']}",
                                on_change=_toggle_skip_item, args=(x["id"],))
                    c2.button("🗑", key=f"sk_d_{x['id']}", help="刪除這個項目", on_click=_del_skip_item, args=(x["id"],))
                a1, a2 = st.columns([4, 1], vertical_alignment="bottom")
                a1.text_input("新增自己的項目", key="sk_new", placeholder="例如：習題、附錄、課程公告、致謝",
                              help="新增後預設是勾選的；由 AI 依文字判斷要略過哪些內容（只對 AI 生成有效）。")
                a2.button("＋ 新增", on_click=_add_skip_item)
            with st.container(border=True):
                st.markdown("##### 三、非選題答案格式")
                w_rules = st.text_area("格式指令", style_saved["written_rules"], height=100, key="st_w_rules",
                                       placeholder="例如：\n- 答案分「結論／理由／例子」三段\n- 每段不超過兩句\n- 評分指引列出 3 個得分關鍵詞")
                def _w_pdf_loaded():
                    f_ = st.session_state.get("st_w_pdf")
                    if f_ is None:
                        return
                    try:
                        txt_ = pdf_bytes_to_text(f_.getvalue())
                        if txt_:
                            st.session_state["st_w_ex"] = txt_
                            st.session_state["_w_pdf_msg"] = ("ok", f"已從 {f_.name} 讀入 {len(txt_)} 字，可再修改；記得按下方「儲存風格設定」。")
                        else:
                            st.session_state["_w_pdf_msg"] = ("warn", "這份 PDF 沒有可讀的文字層（可能是掃描檔），請改貼文字。")
                    except Exception as e_:
                        st.session_state["_w_pdf_msg"] = ("warn", f"讀取 PDF 失敗：{e_}")
                w_ex = st.text_area("範例答案（貼上你自己寫的非選題答案，或在下方上傳 PDF）", style_saved["written_example"], height=140, key="st_w_ex")
                st.file_uploader("上傳 PDF 作為範例答案", type=["pdf"], key="st_w_pdf", on_change=_w_pdf_loaded)
                _m_ = st.session_state.get("_w_pdf_msg")
                if _m_:
                    (st.success if _m_[0] == "ok" else st.warning)(_m_[1])
            if st.button("💾 儲存風格設定", type="primary"):
                store.set_style({"note_rules": n_rules, "note_example": n_ex, "written_rules": w_rules, "written_example": w_ex})
                st.toast("已儲存筆記風格，下次生成筆記／出題時會套用。", icon="✅")

    if "gen_msg" in st.session_state:
        msg, errs = st.session_state.pop("gen_msg")
        st.success(msg)
        for e in errs:
            st.warning(f"AI 生成提醒：{e}")

    st.divider()

    with st.expander("📖筆記管理", expanded=True):
        def _goto_note(nid):
            n_ = store.note(nid)
            if n_:
                st.session_state["note_view_mode"] = "逐則（下拉選單）"
                st.session_state["note_status_filter"] = "全部"
                st.session_state["note_pick"] = note_label(n_)

        f1, f2 = st.columns([1, 3])
        status_filter = f1.selectbox("學習狀態", ["全部"] + STATUS_ORDER, key="note_status_filter",
                                     format_func=lambda x: x if x == "全部" else f"{dot(x)} {x}")
        view_mode = f2.radio("檢視方式", ["逐則（下拉選單）", "依資料彙整成文件", "心智圖（大標、小標）"],
                             horizontal=True, key="note_view_mode")
        notes = list_notes(course_id, status_filter)
        if not notes:
            st.info("目前沒有符合條件的筆記。")
        elif view_mode.startswith("逐則"):
            mapping = {note_label(n): int(n["note_id"]) for n in notes}
            selected_note = st.selectbox("筆記列表", list(mapping), key="note_pick")
            note = store.note(mapping[selected_note])
            nid = int(note["note_id"])
            left, right = st.columns([3, 1])
            with left:
                st.markdown(f"### {dot(note['status'])} {note['heading']}")
                st.caption(f"{dot(note['status'])} {note['status']}｜來源：{note['src_name']}｜位置：{note['location']}")
                st.markdown(note["content"])
                if is_english(note["content"]):
                    show_translation(note["content"], f"tr_note_{nid}", "🌐 翻譯這則筆記為繁體中文")
            with right:
                st.metric("關聯來源", len(store.note_sources(nid)))
                if st.button("✏️ 編輯筆記", key=f"one_edit_{nid}"):
                    edit_note_dialog(nid)
                if st.button("📚 查看原始來源", key=f"one_src_{nid}"):
                    source_dialog(nid)
                if st.button("➕ 新增非選題", key=f"one_q_{nid}"):
                    question_dialog(nid)
                course_map = course_options()
                dest = st.selectbox("移至課程", list(course_map), key=f"note_dest_{nid}")
                if st.button("移動筆記及題目", key=f"one_mv_{nid}"):
                    store.assign_note_course(nid, course_map[dest])
                    flash(f"已把筆記移到「{dest}」", "📦")
                    st.rerun()
        elif view_mode.startswith("心智圖"):
            if not HAS_FLOW:
                st.warning("尚未安裝 streamlit-flow-component，改用靜態圖（不能拖曳）。請確認 requirements.txt 有 streamlit-flow-component。")
            doc_rows = {}
            for n in notes:
                doc_rows.setdefault(int(n["src_id"]), []).append(n)
            # 只列出「有標題階層、至少畫得出兩個以上節點」的資料；只會剩一個節點的資料不提供
            ok_docs = {k: v for k, v in doc_rows.items()
                       if len(build_heading_tree(v, "只看大標", v[0]["src_name"], False)[0]) > 1}
            if not ok_docs:
                st.info("這些筆記沒有標題階層（例如錄音或沒有章節標題的資料），畫不出心智圖。請改用「逐則」或「依資料彙整成文件」檢視。")
            else:
                scope_labels = {"整個課程（所有資料）": None}
                scope_labels.update({f"📄 {v[0]['src_name']}": k for k, v in ok_docs.items()})
                mc1, mc2, mc3, mc4 = st.columns([3, 2, 2, 2])
                scope_lbl = mc1.selectbox("要畫哪些資料", list(scope_labels), key="mm_scope")
                depth_lbl = mc2.selectbox("顯示層級", MM_DEPTHS, index=1, key="mm_depth")
                layout_lbl = mc3.selectbox("排版", MM_LAYOUTS, key="mm_layout")
                max_lbl = mc4.selectbox("每個標題最多顯示幾個小標", list(MM_MAX), index=3, key="mm_max",
                                        help="超過的會收成一個「…另 N 項」節點，點它可以看被收起來的筆記。")
                scope_id = scope_labels[scope_lbl]
                scope_notes = [n for v in ok_docs.values() for n in v] if scope_id is None else ok_docs.get(scope_id, [])
                root_label = store.course_name(course_id) if scope_id is None else scope_notes[0]["src_name"]
                tnodes, sec_notes = build_heading_tree(scope_notes, depth_lbl, root_label,
                                                       multi_doc=scope_id is None and len(ok_docs) > 1, max_children=MM_MAX[max_lbl])
                sig = hashlib.sha1(("|".join(f"{x['id']}:{x.get('status', '')}" for x in tnodes) + depth_lbl + layout_lbl).encode()).hexdigest()[:12]
                pos_key = "mm_pos." + hashlib.sha1(f"{scope_id}|{depth_lbl}|{max_lbl}|{layout_lbl}".encode()).hexdigest()[:12]
                if len(tnodes) <= 1:
                    st.info("這樣的設定只會畫出 1 個節點，請把「顯示層級」改成更深的層級。")
                else:
                    if len(tnodes) > 120:
                        st.warning("節點偏多，建議把「顯示層級」改成只看大標，或把「每個標題最多顯示幾個小標」調小。")
                    if st.button("🧠 開啟心智圖", type="primary", key="mm_open"):
                        st.session_state.pop("mm_sel", None)
                        mind_dialog(tnodes, sec_notes, scope_notes, sig, pos_key, layout_lbl, _goto_note,
                                    f"mm_custom.{course_id}")
        else:
            by_doc = {}
            for n in notes:
                by_doc.setdefault(int(n["src_id"]), []).append(n)
            doc_labels = {f"📄 {v[0]['src_name']}（{len(v)} 則）": k for k, v in by_doc.items()}
            pick_doc = st.selectbox("選擇資料", list(doc_labels), key="doc_pick")
            doc_notes = sorted(by_doc[doc_labels[pick_doc]], key=lambda r: r["note_id"])
            counts = {s_: sum(1 for n in doc_notes if n["status"] == s_) for s_ in STATUS_ORDER}
            st.caption("　".join(f"{dot(s_)} {s_} {c}" for s_, c in counts.items()))
            md_doc = doc_markdown(doc_notes)
            d1, d2, _ = st.columns([1, 1, 3])
            d1.download_button("⬇️ 下載 Markdown", md_doc, f"{doc_notes[0]['src_name']}_notes.md", "text/markdown", key="dl_doc_md")
            d2.download_button("⬇️ 下載 HTML", md_to_html(md_doc, doc_notes[0]["src_name"]),
                               f"{doc_notes[0]['src_name']}_notes.html", "text/html", key="dl_doc_html")
            st.markdown(f"# {doc_notes[0]['src_name']}")
            for n in doc_notes:
                nid = int(n["note_id"])
                with st.container(border=True):
                    if n["heading"].startswith(OVERVIEW_TAG):
                        st.markdown("### 📌 全文總覽")
                    else:
                        st.markdown(f"### {dot(n['status'])} {n['heading']}")
                        st.caption(f"{n['status']}｜位置：{n['location']}")
                    st.markdown(n["content"])
                    note_buttons(nid, "doc")


# ---------------------------------------------------------------------- 測驗
def unit_of(n, depth):
    sec = section_of(n["location"], depth)
    return f"{n['src_name']}｜{sec}" if sec else f"{n['src_name']}｜（整份資料）"


def build_quiz(cands, count, qmode, regenerate, use_ai, status):
    """依序處理候選筆記：已有題目就沿用，沒有就請 AI 出（失敗改用離線規則）"""
    freq = term_freq(store.chunk_texts())
    pool = [t for t, c in freq.most_common(80) if c >= 2]
    style_now = store.get_style()
    items, pos, errors, ai_n = [], 0, [], 0
    while len(items) < count and pos < len(cands):
        batch = cands[pos:pos + (count - len(items))]
        base, pos = pos, pos + len(batch)
        plan = []
        for k, n in enumerate(batch):
            desired = ("選擇題" if (base + k) % 2 == 0 else "非選題") if qmode == "混合出題" else qmode
            old = [] if regenerate else store.questions_of(n["note_id"])
            q = next((x for x in old if (x["question_type"] if "question_type" in x.keys() else "選擇題") == desired), None)
            if q is not None:
                items.append((int(n["note_id"]), int(q["question_id"])))
            else:
                plan.append((int(n["note_id"]), n["heading"], strip_md(n["content"]), n["content"], n["src_text"], desired))
        if not plan:
            continue
        results = [None] * len(plan)
        if use_ai:
            outs = parallel_map(lambda p: ai_make_question(p[1], p[2], p[5], p[4], style_now), plan,
                                progress=lambda d, t: status.write(f"AI 出題中… {d}/{t}"))
            for k, (ok, v) in enumerate(outs):
                if ok and v:
                    results[k] = v
                    ai_n += 1
                elif not ok and str(v) not in errors:
                    errors.append(str(v))
        for (nid, heading, plain, content, _src, desired), data in zip(plan, results):
            if data is None:
                data = make_question(plain, freq, pool) if desired == "選擇題" else make_written_question(heading, content)
                if data:
                    data["question_type"] = desired
            if data:
                store.add_question(nid, data)
                items.append((nid, int(store.questions_of(nid)[-1]["question_id"])))
    return items, errors, ai_n


with tab_quiz:
    st.subheader("測驗")
    notes = list_notes(course_id)
    cfg = current_cfg()
    ai_ok = provider_ready(cfg)
    qnotes = sorted([n for n in notes if not n["heading"].startswith(OVERVIEW_TAG)], key=lambda r: r["note_id"])
    if qnotes:
        st.markdown("##### 1. 選擇要測驗的單元")
        unit_mode = st.radio("單元切分方式", ["依章（第 1 層標題）", "依節（第 1～2 層標題）"], horizontal=True,
                             help="單元來自資料裡的標題層級（PDF 目錄、章節標題）。沒有標題的資料（例如錄音）會算成一個「整份資料」單元。")
        depth = 1 if unit_mode.startswith("依章") else 2
        units = {}
        for n in qnotes:
            units.setdefault(unit_of(n, depth), []).append(n)
        unit_labels = {f"{u}（{len(v)} 則筆記）": u for u, v in units.items()}
        chosen = st.multiselect("單元（可複選，預設全選）", list(unit_labels), default=list(unit_labels))
        chosen_units = {unit_labels[x] for x in chosen}
        pool_notes = [n for n in qnotes if unit_of(n, depth) in chosen_units]
        st.caption("目前選到：" + (f"{len(chosen_units)} 個單元、{len(pool_notes)} 則筆記" if pool_notes else "尚未選擇單元"))

        st.markdown("##### 2. 設定題目")
        c1, c2, c3 = st.columns(3)
        count = c1.number_input("題數", 1, 50, min(50, max(1, int(store.get_setting("pref.q_count", "5") or 5))))
        qmode = c2.selectbox("題型", QUIZ_TYPES, index=QUIZ_TYPES.index(store.get_setting("pref.q_type", QUIZ_TYPES[0])) if store.get_setting("pref.q_type", QUIZ_TYPES[0]) in QUIZ_TYPES else 0)
        scope = c3.selectbox("範圍", ["優先練習（需加強／待確認／未練習）", "全部筆記"])
        use_ai_q = st.checkbox(f"用 AI（{PROVIDERS[cfg['provider']].split('（')[0]}）出題", value=ai_ok, disabled=not ai_ok,
                               help="取消勾選會改用離線規則（把重點詞挖空，題目較單調）。")
        regenerate = st.checkbox("忽略已存的題目，重新出新題", value=False)
        if st.button("開始測驗", type="primary", disabled=not pool_notes):
            cands = list(pool_notes) if scope.startswith("全部") else \
                ([n for n in pool_notes if n["status"] != "已掌握"] or list(pool_notes))
            random.shuffle(cands)
            status = st.empty()
            with st.spinner("準備題目中…"):
                items, errs, ai_n = build_quiz(cands, int(count), qmode, regenerate, bool(use_ai_q and ai_ok), status)
            status.empty()
            if not items:
                st.error("無法產生題目，請換個單元或先確認筆記內容。" + (f"（{errs[0]}）" if errs else ""))
            else:
                if errs:
                    st.warning(f"AI 出題有 {len(errs)} 種錯誤，已改用離線規則補上：{errs[0]}")
                st.session_state.quiz_items = items
                st.session_state.quiz_index = 0
                st.session_state.quiz_score = 0
                st.session_state.quiz_gradable = 0
                st.session_state.quiz_submitted = False
                quiz_save()
                st.rerun()
        if "quiz_items" not in st.session_state:        # 手機鎖屏後重新連線：接續上次沒做完的測驗
            quiz_restore()
        if st.session_state.get("quiz_notice"):
            st.info(st.session_state.pop("quiz_notice"))
        items = st.session_state.get("quiz_items", [])
        qi = st.session_state.get("quiz_index", 0)
        if items and qi < len(items):
            st.divider()
            nid, qid = items[qi]
            n = store.note(nid)
            q = store.db.execute("SELECT * FROM questions WHERE question_id=?", (qid,)).fetchone()
            kind = q["question_type"] if "question_type" in q.keys() else "選擇題"
            st.progress((qi + 1) / len(items), text=f"第 {qi + 1}/{len(items)} 題｜{kind}")
            st.markdown(f"**{q['prompt']}**")
            options = json.loads(q["options"] or "[]")
            q_en = is_english(q["prompt"] + " " + " ".join(options))
            if q_en:
                show_translation(q["prompt"] + ("\n\n" + "\n".join(f"- {o}" for o in options) if options else ""),
                                 f"tr_q_{qid}", "🌐 翻譯題目")
            if not st.session_state.quiz_submitted:
                with st.form(f"quiz_form_{qid}", border=False):
                    if kind == "選擇題":
                        answer = st.radio("選擇答案", options, key=f"answer_{qid}")
                    else:
                        answer = st.text_area("作答", key=f"answer_{qid}")
                    confidence = st.radio("信心程度", CONF_TEXT, horizontal=True, key=f"confidence_{qid}")
                    if kind == "非選題":
                        st.caption("非選題送出後會顯示參考答案，請自行對照；系統依你的信心程度記錄。")
                    go_answer = st.form_submit_button("送出答案", type="primary")
                if go_answer:
                    if not (answer or "").strip():
                        st.warning("請先作答。")
                    else:
                        correct = (answer == q["answer"]) if kind == "選擇題" else CONF_TEXT.index(confidence) <= 1
                        conf = CONF_TEXT.index(confidence)
                        status_new = "需加強" if not correct else ("已掌握" if conf == 0 else "待確認")
                        store.add_attempt(qid, nid, answer, correct, conf, status_new)
                        st.session_state.quiz_submitted = True
                        st.session_state.quiz_correct = correct
                        if kind == "選擇題":
                            st.session_state.quiz_score += int(correct)
                            st.session_state.quiz_gradable = st.session_state.get("quiz_gradable", 0) + 1
                        st.session_state.quiz_last_answer = answer
                        quiz_save()
                        st.rerun()
            else:
                if st.session_state.get("quiz_last_answer"):
                    st.caption("你的答案：" + str(st.session_state.quiz_last_answer))
                if kind != "選擇題":
                    st.info("已作答。請對照下方參考答案。")
                    st.markdown(f"**參考答案**\n\n{q['answer']}")
                elif st.session_state.quiz_correct:
                    st.success("答對了。")
                else:
                    st.error(f"答錯了。參考答案：{q['answer']}")
                st.markdown("**解析／原文**")
                st.write(q["explanation"])
                if q_en and (q["explanation"] or "").strip():
                    show_translation(q["explanation"] + (f"\n\n參考答案：{q['answer']}" if kind != "選擇題" else ""),
                                     f"tr_exp_{qid}", "🌐 翻譯解析")
                st.caption(f"來源：{n['src_name']}｜{n['location']}")
                if st.button("下一題" if qi + 1 < len(items) else "完成測驗"):
                    if qi + 1 < len(items):
                        st.session_state.quiz_index += 1
                        st.session_state.quiz_submitted = False
                        st.session_state.quiz_last_answer = None
                        quiz_save()
                        st.rerun()
                    else:
                        _g = st.session_state.get("quiz_gradable", 0)
                        st.session_state["quiz_done"] = (f"測驗完成：選擇題答對 {st.session_state.quiz_score}/{_g} 題。" if _g
                                                         else "測驗完成。") + ("（非選題不計分。）" if _g < len(items) else "")
                        st.session_state.quiz_items = []
                        quiz_save()
                        st.rerun()
        if "quiz_done" in st.session_state:
            st.success(st.session_state.pop("quiz_done"))
    else:
        st.info("本課程尚無筆記，請先生成筆記。")

    st.markdown("#### 本課程題目庫")
    for n in list_notes(course_id):
        questions = store.questions_of(n["note_id"])
        if questions:
            with st.expander(f"{n['heading']}｜{len(questions)} 題"):
                for q in questions:
                    st.write(q["prompt"])
                    st.caption("參考答案：" + (q["answer"] or "").replace("\n", " "))
                    if q["explanation"]:
                        st.caption("解析：" + q["explanation"].replace("\n", " "))
                    st.divider()

# ---------------------------------------------------------------------- 課程歸檔
with tab_archive:
    st.subheader("課程歸檔管理")
    st.caption("將資料來源移至其他課程時，該來源衍生的筆記與題目會同步更新課程。")
    courses = course_options()
    for src in list_sources(None):
        c1, c2, c3 = st.columns([3, 2, 1])
        c1.write(f"📄 {src['name']}（{src['kind']}）")
        c1.caption(f"{src['chunk_count']} 個來源區塊｜目前：{store.course_name(src['course_id'])}")
        cur_name = store.course_name(src["course_id"])
        dest = c2.selectbox("歸檔課程", list(courses), index=list(courses).index(cur_name) if cur_name in courses else 0,
                            key=f"archive_{src['source_id']}")
        if c3.button("更新", key=f"archive_btn_{src['source_id']}"):
            store.assign_source_course(src["source_id"], courses[dest])
            st.rerun()
    st.divider()
    summary = []
    for name, cid in courses.items():
        summary.append({"課程": name,
                        "資料": store.db.execute("SELECT COUNT(*) FROM sources WHERE course_id=?", (cid,)).fetchone()[0],
                        "筆記": store.db.execute("SELECT COUNT(*) FROM notes WHERE course_id=?", (cid,)).fetchone()[0],
                        "題目": store.db.execute("SELECT COUNT(*) FROM questions WHERE course_id=?", (cid,)).fetchone()[0]})
    st.dataframe(summary, hide_index=True)

@st.dialog("✏️ 編輯事件", width="large")
def edit_event_dialog(eid):
    e = store.event(eid)
    if not e:
        st.error("找不到這個事件。")
        return
    if str(e.get("source", "")).startswith("匯入"):
        st.caption("於本站修改的內容不會同步，且重新匯入同名行事曆會取代原本的內容。")
    cal_c = course_options()
    t1, t2 = st.columns([3, 1])
    title_ = t1.text_input("標題", e["title"])
    kind_ = t2.selectbox("類型", EVENT_KINDS, index=EVENT_KINDS.index(e["kind"]) if e["kind"] in EVENT_KINDS else 0)
    all_day_ = st.checkbox("全天", value=bool(e["all_day"]))
    d1_ = datetime.strptime(e["start_at"][:10], "%Y-%m-%d").date()
    d2_raw = (e.get("end_at") or "")[:10]
    try:
        d2_ = datetime.strptime(d2_raw, "%Y-%m-%d").date() if d2_raw else d1_
    except ValueError:
        d2_ = d1_
    if all_day_:
        x1, x2 = st.columns(2)
        ds = x1.date_input("開始日期", d1_)
        de = x2.date_input("結束日期（單日事件請與開始日期相同）", max(d2_, d1_))
    else:
        try:
            ts0 = datetime.strptime(e["start_at"][11:16], "%H:%M").time()
        except ValueError:
            ts0 = datetime.strptime("09:00", "%H:%M").time()
        try:
            te0 = datetime.strptime((e.get("end_at") or "")[11:16], "%H:%M").time()
        except ValueError:
            te0 = datetime.strptime("10:00", "%H:%M").time()
        x1, x2, x3 = st.columns([2, 1, 1])
        ds = x1.date_input("日期", d1_)
        ts = x2.time_input("開始", ts0)
        te = x3.time_input("結束", te0)
    k1, k2 = st.columns([1, 3])
    has_c = bool(color_ok(e.get("color")))
    use_c = k1.checkbox("自訂顏色", value=has_c)
    pc = k2.color_picker("事件顏色", value=color_ok(e.get("color")) or ev_color(e))
    l1, l2 = st.columns(2)
    loc_ = l1.text_input("地點", e.get("location") or "")
    names = ["（不指定）"] + list(cal_c)
    cur_name = next((k for k, v in cal_c.items() if v == e.get("course_id")), "（不指定）")
    course_ = l2.selectbox("課程", names, index=names.index(cur_name))
    desc_ = st.text_area("備註", e.get("description") or "", height=90)
    if st.button("儲存修改", type="primary"):
        if not title_.strip():
            st.error("請輸入標題。")
            return
        if all_day_:
            if de < ds:
                st.error("結束日期不能早於開始日期。")
                return
            ev = {"start": ds.isoformat(), "end": de.isoformat() if de > ds else ""}
        else:
            if te <= ts:
                st.error("結束時間必須晚於開始時間。")
                return
            ev = {"start": f"{ds.isoformat()}T{ts:%H:%M}", "end": f"{ds.isoformat()}T{te:%H:%M}"}
        ev.update({"title": title_.strip(), "all_day": all_day_, "location": loc_.strip(), "description": desc_.strip(),
                   "kind": kind_, "color": pc if use_c else ""})
        store.update_event(eid, ev, None if course_ == "（不指定）" else cal_c[course_])
        flash("已更新事件", "🗓️")
        st.rerun()


# ---------------------------------------------------------------------- 行事曆
with tab_calendar:
    st.subheader("行事曆")
    today = today_tw()
    y, m = st.session_state.setdefault("cal_ym", (today.year, today.month))
    nav = st.columns([1, 1, 1, 5])
    if nav[0].button("◀ 上個月"):
        st.session_state["cal_ym"] = (y - 1, 12) if m == 1 else (y, m - 1)
        st.rerun()
    if nav[1].button("今天"):
        st.session_state["cal_ym"] = (today.year, today.month)
        st.rerun()
    if nav[2].button("下個月 ▶"):
        st.session_state["cal_ym"] = (y + 1, 1) if m == 12 else (y, m + 1)
        st.rerun()
    nav[3].markdown(f"### {y} 年 {m} 月")
    cal_courses = course_options()
    f1, f2 = st.columns([2, 3])
    flt = f1.selectbox("顯示課程", ["全部課程"] + list(cal_courses), key="cal_filter")
    show_rev = f2.checkbox("顯示複習提醒（依作答結果排定的到期日）", value=True)
    flt_id = None if flt == "全部課程" else cal_courses[flt]
    first_d, last_d = date(y, m, 1), date(y, m, pycal.monthrange(y, m)[1])
    month_events = store.events_between(first_d.isoformat(), last_d.isoformat(), flt_id)
    reviews = store.review_due_counts(first_d.isoformat(), last_d.isoformat(), flt_id) if show_rev else {}
    st.markdown(month_grid_html(y, m, month_events, reviews, today), unsafe_allow_html=True)

    st.markdown("#### 本月事件")
    if not month_events:
        st.caption("這個月沒有事件。")
    for e in month_events:
        r = st.columns([2, 1, 5, 2, 1, 1])
        _end = (e.get("end_at") or "")[:10]
        r[0].write(e["start_at"][:10] + ("" if e["all_day"] else " " + e["start_at"][11:16])
                   + (f" ～ {_end}" if _end and _end != e["start_at"][:10] else ""))
        r[1].color_picker(f"{e['title']} 的顏色", value=ev_color(e), key=f"evc_{e['event_id']}", label_visibility="collapsed",
                          help=f"{e['kind']}｜點一下可改這個事件的顏色",
                          on_change=lambda _id=e["event_id"]: store.set_event_color(_id, st.session_state[f"evc_{_id}"]))
        r[2].write(e["title"] + (f"　📍{e['location']}" if e["location"] else ""))
        r[3].caption(e["source"])
        if r[4].button("✏️", key=f"edit_ev_{e['event_id']}", help="編輯這個事件（標題、日期時間、地點、課程、備註、顏色）"):
            edit_event_dialog(e["event_id"])
        if r[5].button("🗑", key=f"del_ev_{e['event_id']}", help="刪除"):
            store.delete_event(e["event_id"])
            st.rerun()

    if show_rev:
        rev_rows = store.review_due_notes(first_d.isoformat(), last_d.isoformat(), flt_id)
        if rev_rows:
            st.markdown("#### 本月複習提醒（月曆上的綠色「🔁 複習」）")
            st.caption("複習日為預設排定，可自行修改。")
            for rv in rev_rows:
                q = st.columns([2, 6, 3])
                q[0].write(rv["d"])
                q[1].write("🔁 " + rv["heading"])
                q[2].date_input("複習日", value=datetime.strptime(rv["d"], "%Y-%m-%d").date(), key=f"rvd_{rv['note_id']}",
                                label_visibility="collapsed",
                                on_change=lambda _n=rv["note_id"]: store.set_review_due(_n, st.session_state[f"rvd_{_n}"].isoformat()))

    with st.expander("🔎 所有事件（跨月份搜尋、編輯、刪除）"):
        q1, q2 = st.columns([3, 2])
        kw = q1.text_input("搜尋標題／地點／備註", key="ev_kw")
        srcs_all = ["（全部）"] + sorted({r[0] for r in store.db.execute("SELECT DISTINCT source FROM events")})
        src_pick = q2.selectbox("來源", srcs_all, key="ev_src")
        found = store.all_events(kw, None if src_pick == "（全部）" else src_pick)
        st.caption(f"共 {len(found)} 筆" + ("（最多顯示 300 筆，請用搜尋縮小範圍）" if len(found) >= 300 else ""))
        for e in found:
            r = st.columns([2, 6, 2, 1, 1])
            r[0].write(e["start_at"][:10] + ("" if e["all_day"] else " " + e["start_at"][11:16]))
            r[1].write(e["title"] + (f"　📍{e['location']}" if e["location"] else ""))
            r[2].caption(e["source"])
            if r[3].button("✏️", key=f"all_edit_{e['event_id']}", help="編輯"):
                edit_event_dialog(e["event_id"])
            if r[4].button("🗑", key=f"all_del_{e['event_id']}", help="刪除"):
                store.delete_event(e["event_id"])
                st.rerun()

    st.markdown("#### 新增事件")
    with st.form("add_event_form", clear_on_submit=True):
        a1, a2 = st.columns([3, 1])
        title = a1.text_input("標題", placeholder="例如：計算機概論期中考")
        kind = a2.selectbox("類型", EVENT_KINDS)
        b1, b2, b3, b4 = st.columns([2, 1, 1, 1])
        d_start = b1.date_input("日期", value=today)
        all_day = b2.checkbox("全天", value=True)
        t_start = b3.time_input("開始", value=datetime.strptime("09:00", "%H:%M").time())
        t_end = b4.time_input("結束", value=datetime.strptime("10:00", "%H:%M").time())
        k1, k2 = st.columns([1, 3])
        use_color = k1.checkbox("自訂顏色", value=False, help="不勾選就使用「類型」的預設顏色（考試紅、作業橘、上課藍…）")
        pick_color = k2.color_picker("事件顏色", value="#1a73e8")
        c1, c2 = st.columns(2)
        loc = c1.text_input("地點（選填）")
        course_pick = c2.selectbox("課程（選填）", ["（不指定）"] + list(cal_courses))
        desc = st.text_area("備註（選填）", height=70)
        if st.form_submit_button("新增", type="primary"):
            if not title.strip():
                st.error("請輸入標題。")
            elif not all_day and t_end <= t_start:
                st.error("結束時間必須晚於開始時間。")
            else:
                ev = {"title": title.strip(), "all_day": all_day, "location": loc.strip(), "description": desc.strip(),
                      "kind": kind, "start": d_start.isoformat(), "end": "",
                      "color": pick_color if use_color else ""}
                if not all_day:
                    ev["start"] = f"{d_start.isoformat()}T{t_start:%H:%M}"
                    ev["end"] = f"{d_start.isoformat()}T{t_end:%H:%M}"
                store.add_event(ev, None if course_pick == "（不指定）" else cal_courses[course_pick])
                st.success("已新增。")
                st.rerun()

    st.divider()
    if True:
        st.markdown("此網站不提供自動雙向同步。你可以把外部行事曆以 .ics 標準格式匯入到這裡，也可把這裡的考試、作業匯出到你的行事曆。")
        t_imp, t_exp, t_one = st.tabs(["⬇️ 匯入到本站", "⬆️ 匯出到你的行事曆", "單一事件"])
        with t_imp:
            how = st.radio("來源", ["台大行事曆（預設）", "上傳 .ics 檔", "貼上行事曆網址"], horizontal=True)
            ics_file, ics_url = None, ""
            if how.startswith("台大"):
                ics_url = NTU_CAL_URL
                st.caption("學校公開的行事曆，直接按下方「匯入行事曆」即可；再匯入一次會取代舊的。")
            elif how == "上傳 .ics 檔":
                ics_file = st.file_uploader("選擇 .ics 檔", type=["ics"], key="ics_up")
            else:
                ics_url = st.text_input("行事曆網址（https:// 或 webcal://）", type="password",
                                        help="Google 的「iCal 格式的私密網址」等於一把鑰匙，所以這裡用密碼欄遮住；程式不會把它存起來。")
            i1, i2 = st.columns(2)
            imp_label = i1.text_input("來源名稱（重新匯入同名稱會取代舊的）", "台大行事曆" if how.startswith("台大") else "我的行事曆",
                                      key="imp_label_ntu" if how.startswith("台大") else "imp_label_my")
            imp_course = i2.selectbox("歸到課程", ["（不指定）"] + list(cal_courses), key="imp_course")
            st.caption("重複事件會自動展開。")
            rng_mode = st.selectbox("匯入範圍", ["全部（不限時間）", "自訂起迄日期"],
                                    help="預設全部匯入。沒有結束日的重複事件（例如每週上課）只會展開到 5 年後。")
            if rng_mode.startswith("自訂"):
                rr1, rr2 = st.columns(2)
                rng_a = rr1.date_input("從", today - timedelta(days=365), key="rng_a")
                rng_b = rr2.date_input("到", today + timedelta(days=730), key="rng_b")
            else:
                rng_a, rng_b = date(1990, 1, 1), today + timedelta(days=365 * 5)
            if st.button("匯入行事曆", disabled=not (ics_file or ics_url.strip())):
                try:
                    with st.spinner("讀取行事曆…"):
                        raw_ics = ics_file.getvalue() if ics_file else fetch_bytes(ics_url)
                        if len(raw_ics) > MAX_ICS_BYTES:
                            raise ValueError("行事曆檔案超過 3 MB。")
                        evs = parse_ics(raw_ics, rng_a, rng_b)
                    n_new = store.replace_imported("匯入：" + (imp_label.strip() or "行事曆"), evs,
                                                   None if imp_course == "（不指定）" else cal_courses[imp_course])
                    st.session_state["cal_msg"] = f"已匯入 {n_new} 筆事件。" if n_new else \
                        "WARN:網址讀取成功，但你選的匯入範圍內沒有任何事件。請確認貼的是「你自己日曆」的私密網址（含 private-、結尾 basic.ics）；網址含 import.calendar.google.com 的是匯入來的日曆，內容可能是空的。"
                    st.rerun()
                except Exception as e:
                    st.error(str(e))
            if "cal_msg" in st.session_state:
                _m = st.session_state.pop("cal_msg")
                (st.warning(_m[5:]) if _m.startswith("WARN:") else st.success(_m))
            srcs = store.imported_sources()
            if srcs:
                st.markdown("**已匯入的行事曆**")
                for s_name, s_n, s_min, s_max in srcs:
                    z1, z2 = st.columns([5, 1])
                    z1.write(f"{s_name}（{s_n} 筆，{s_min} ～ {s_max}）")
                    if z2.button("移除", key=f"rm_src_{s_name}"):
                        store.delete_imported(s_name)
                        st.rerun()
            with st.expander("怎麼取得 .ics／網址（各家選單名稱可能依版本或機型略有不同）"):
              st.markdown(
                "- **Google**：電腦版 Google 行事曆 → 該行事曆的「設定及共用」→ 複製「iCal 格式的私密網址」貼到上面；"
                "或在「匯入及匯出」匯出 .ics。\n"
                "- **Apple**：Mac 的行事曆 App → 檔案 → 匯出 → 行事曆封存檔（.ics）；iCloud 的公開行事曆網址（webcal://）也可貼上。\n"
                "- **Samsung**：三星行事曆通常已和 Google 或 Samsung 帳號同步，若同步到 Google，用上面 Google 的方法即可；"
                "也可在三星行事曆 App 的選單找匯入／匯出 .ics。")
        with t_exp:
            only_mine = st.checkbox("只匯出在本站新增的事件（建議：避免把從 Google 匯入的事件又匯回去而重複）", value=True)
            inc_rev = st.checkbox("包含未來 90 天的「複習提醒」", value=False)
            exp_events = [e for e in store.events_between("0000-01-01", "9999-12-31") if not (only_mine and e["source"].startswith("匯入："))]
            if inc_rev:
                d_end = today + timedelta(days=90)
                for d_iso, n in sorted(store.review_due_counts(today.isoformat(), d_end.isoformat()).items()):
                    exp_events.append({"event_id": f"r{d_iso}", "uid": f"review-{d_iso}@notequiz", "title": f"複習 {n} 則筆記",
                                       "start_at": d_iso, "end_at": d_iso, "all_day": True, "location": "", "kind": "複習",
                                       "description": "到 Note & Quiz 的「測驗」分頁複習"})
            st.caption(f"將匯出 {len(exp_events)} 筆事件。")
            st.download_button("⬇️ 下載 note_quiz_calendar.ics", build_ics(exp_events), "note_quiz_calendar.ics",
                               "text/calendar", disabled=not exp_events)
            st.markdown(
                "**匯入你的行事曆**\n"
                "- **Google**：電腦版行事曆 → 設定 → 匯入及匯出 → 選擇下載的 .ics。\n"
                "- **Apple**：雙擊 .ics 檔（Mac），或在 iPhone 用「檔案」App 點開 .ics → 加入行事曆。\n"
                "- **Samsung**：用三星行事曆（或「我的檔案」）開啟 .ics 檔並匯入；若手機已同步 Google 帳號，也可先匯入 Google。")
        with t_one:
            pool_ev = store.events_between(today.isoformat(), (today + timedelta(days=365)).isoformat())
            if not pool_ev:
                st.caption("未來一年沒有事件。")
            else:
                pick_map = {f"{e['start_at'][:10]}｜{e['title']}": e for e in pool_ev}
                pick = pick_map[st.selectbox("選一個事件", list(pick_map))]
                st.link_button("➕ 加到 Google 行事曆", google_event_url(pick))
                st.download_button("⬇️ 下載這個事件（.ics，Apple／Samsung 可用）", build_ics([pick]),
                                   "event.ics", "text/calendar", key="one_ics")

# ---------------------------------------------------------------------- 設定
with tab_settings:
    st.markdown("### 設定")
    cfg_now = current_cfg()
    prov = cfg_now["provider"]

    st.markdown("#### 🔌 AI 連線")
    model_now = {"claude": cfg_now["claude_model"], "openai": cfg_now["openai_model"], "ollama": cfg_now["ollama_model"]}[prov]
    using_owner = bool(cfg_now["keys"][prov][1])
    m1, m2, m3 = st.columns(3)
    m1.metric("目前的 AI", PROVIDERS[prov].split("（")[0])
    m2.metric("模型", model_now)
    m3.metric("語音轉文字", STT_PROVIDERS.get(cfg_now["stt"], "").split("（")[0])
    if provider_ready(cfg_now):
        if using_owner:
            st.caption(f"使用站長提供的金鑰：本次連線已用 {cfg_now['counter']['n']} / {cfg_now['cap']} 次 AI 呼叫。"
                       "想不受次數限制，可以在側邊欄填入自己的 API 金鑰。")
        else:
            st.caption("使用你自己的金鑰（或本機模型），不受站長的次數上限限制。")
    else:
        st.warning("尚未設定 AI 金鑰：目前只能用離線摘要與 Tesseract。請到側邊欄「AI 設定」填入金鑰。")
    if st.button("🔌 測試目前的 AI 連線"):
        try:
            with st.spinner("連線中…"):
                reply = llm_text("請只回覆兩個字母：OK", 100)
            st.success(f"連線成功（{PROVIDERS[current_cfg()['provider']].split('（')[0]}）。回覆：{reply[:40]}")
        except Exception as e:
            st.error(str(e))
    if prov == "ollama" and st.button("列出 Ollama 已安裝模型"):
        try:
            installed = ollama_models()
            st.success("已連線。已安裝模型：" + (", ".join(installed) if installed else "尚無模型"))
        except Exception as e:
            st.error(str(e))
    st.caption("手寫 PDF／圖片預設用雲端 AI 視覺辨識；Tesseract 只在沒有金鑰時作為備案（適合印刷文字）。錄音轉文字預設用 OpenAI Whisper。")

    st.divider()
    st.markdown("#### 📊 學習統計（目前課程）")
    course_notes = list_notes(course_id)
    cnt = {s_: sum(1 for n in course_notes if n["status"] == s_) for s_ in STATUS_ORDER}
    cols = st.columns(len(STATUS_ORDER))
    for col, s_ in zip(cols, STATUS_ORDER):
        col.metric(f"{dot(s_)} {s_}", cnt[s_])
    n_att, n_ok = store.learning_stats(course_id)
    a1, a2, a3 = st.columns(3)
    a1.metric("筆記總數", len(course_notes))
    a2.metric("作答次數", n_att)
    a3.metric("答對率", f"{n_ok / n_att:.0%}" if n_att else "—")
    if course_notes:
        mastered = cnt["已掌握"] / len(course_notes)
        st.progress(mastered, text=f"🟢 已掌握 {mastered:.0%}")

    st.divider()
    st.markdown("#### 🎛️ 預設值")
    st.caption("這些預設會套用在匯入欄與測驗設定，每次仍然可以個別修改。")
    d1, d2 = st.columns(2)
    p_vis = d1.checkbox("匯入圖片時，預設勾選「AI 視覺辨識」", value=pref_bool("vision", False))
    p_fix = d2.checkbox("匯入錄音時，預設勾選「AI 修正語音轉文字」", value=pref_bool("fix"))
    q1, q2 = st.columns(2)
    p_cnt = q1.number_input("測驗預設題數", 1, 50, min(50, max(1, int(store.get_setting("pref.q_count", "5") or 5))))
    cur_qt = store.get_setting("pref.q_type", QUIZ_TYPES[0])
    p_type = q2.selectbox("測驗預設題型", QUIZ_TYPES, index=QUIZ_TYPES.index(cur_qt) if cur_qt in QUIZ_TYPES else 0)
    if st.button("💾 儲存預設值"):
        store.set_setting("pref.vision", "1" if p_vis else "0")
        store.set_setting("pref.fix", "1" if p_fix else "0")
        store.set_setting("pref.q_count", int(p_cnt))
        store.set_setting("pref.q_type", p_type)
        st.toast("已儲存預設值", icon="✅")

    st.divider()
    st.markdown("#### 📤 匯出筆記（目前課程）")
    if course_notes:
        md = build_export_md(sorted(course_notes, key=lambda r: (r["src_id"], r["note_id"])))
        e1, e2, _ = st.columns([1, 1, 3])
        e1.download_button("匯出 Markdown", md, "note_quiz_notes.md", "text/markdown")
        e2.download_button("匯出 HTML", md_to_html(md, "複習筆記"), "note_quiz_notes.html", "text/html")
    else:
        st.caption("目前沒有筆記可以匯出。")
    st.caption("資料備份、還原與刪除工作區在左側欄「資料備份與儲存」。")

    st.divider()
    st.markdown("#### 📖 使用指引")
    if st.button("重新看使用說明"):
        store.set_setting("pref.hide_welcome", "0")
        st.session_state["welcome_pg"] = 0
        welcome_dialog()
    st.markdown(GUIDE_MD)

if store.memory_only:
    st.warning("資料庫無法寫入磁碟，目前資料只暫存於記憶體，關閉後會消失。")
