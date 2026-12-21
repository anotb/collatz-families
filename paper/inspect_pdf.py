"""Render and check the page boxes of the paper."""
from pathlib import Path
import pymupdf as pdf
import math
base=Path(__file__).resolve().parents[1]
(base/'tmp').mkdir(exist_ok=True)
with pdf.open(base/'output/pdf/families.pdf') as d:
    z=.57
    W=math.ceil(d[0].rect.width*z)
    H=math.ceil(d[0].rect.height*z)
    pages=pdf.open()
    check=pages.new_page(width=4*W,height=3*H)
    print('pages',len(d))
    assert len(d)==12
    for i,p in enumerate(d):
        out=base/'tmp'/('preview-%02d.png'%(i+1))
        p.get_pixmap(matrix=pdf.Matrix(1.13,1.13)).save(out)
        r,c=divmod(i,4)
        check.show_pdf_page(pdf.Rect(c*W,r*H,(c+1)*W,(r+1)*H),d,i)
        lines=[block for block in p.get_text('blocks') if block[1]>47 and block[3]<p.rect.height-42]
        bottom=max(b[3] for b in lines)
        if bottom>p.rect.height-53: print('low text',i+1,round(bottom))
    check.get_pixmap().save(base/'tmp'/'sheet.png')
    print('links',[a.get('uri','') for p in d for a in p.get_links()])
