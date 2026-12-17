"""Run with python -m unittest test_pdf_import (no Streamlit or API needed)."""
import ast, io, re, tempfile, unicodedata, unittest
from pathlib import Path
from unittest.mock import patch
import fitz
from PIL import Image, ImageDraw, ImageFont, ImageOps
import pytesseract

source = ast.parse(Path(__file__).with_name('note_quiz_streamlit.py').read_text())
names = {'pdf_layer_bad','read_pdf','ocr_image_checked','preprocess_for_ocr','_ocr_words','clean_ocr_text'}
ns = dict(fitz=fitz, io=io, re=re, unicodedata=unicodedata, Image=Image, ImageOps=ImageOps, pytesseract=pytesseract, OCR_LANG='eng', OCR_MAX_SIDE=3500, OCR_WORD_MIN_CONF=50, OCR_MIN_KEEP_RATIO=.5, OCR_PAGE_MIN_CONF=60, OCR_MIN_CHARS=8, HANDWRITING_HINT='')
exec(compile(ast.Module(body=[n for n in source.body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),'pdf_functions','exec'),ns)

class PDFTests(unittest.TestCase):
    def test_mixed(self):
        with tempfile.TemporaryDirectory() as d:
            path = str(Path(d)/'mixed.pdf')
            with fitz.open() as doc:
                doc.new_page().insert_text((72,72),'Legal obligations and contracts.')
                im=Image.new('RGB',(1200,400),'white')
                ImageDraw.Draw(im).text((30,50),'Scanned legal lecture notes',font=ImageFont.truetype('DejaVuSans.ttf',48),fill='black')
                buf=io.BytesIO(); im.save(buf,format='PNG')
                page=doc.new_page(); page.insert_image(page.rect,stream=buf.getvalue())
                doc.new_page(); doc.save(path)
            warnings=[]; progress=[]
            with patch.dict(ns, {'vision_transcribe':lambda _: self.fail('Unexpected API call')}):
                fast=ns['read_pdf'](path,mode='fast',warn=warnings.append,progress=progress.append)
                self.assertEqual(len(fast),1)
                auto=ns['read_pdf'](path,mode='auto',ocr_lang='eng',warn=warnings.append)
                self.assertEqual(len(auto),2)
                self.assertIn('Scanned legal lecture notes',auto[1][0])
                self.assertTrue(any('第3頁' in w for w in warnings))
                self.assertTrue(progress)
    def test_unicode(self):
        self.assertFalse(ns['pdf_layer_bad']('Überprüfung der äußeren Umstände'))
        self.assertFalse(ns['pdf_layer_bad']('民法第一百八十四條'))
        self.assertTrue(ns['pdf_layer_bad']('\ufffd\ufffd\ufffd'))

if __name__=='__main__': unittest.main()
