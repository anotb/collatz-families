"""Generate the vector figures and typeset the note locally."""
from io import BytesIO
from math import log2
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from family import translate, observe, truth

INK="#182631"
GREY="#526575"
FAINT="#CEDADE"
MAIN="#056B6B"
ACCENT="#A74222"
PLAIN="#E5F2EE"
WIDTH=465


def label(pdf,x,y,t,font="Helvetica",size=10,color=INK,anchor="left"):
    pdf.setFillColor(HexColor(color))
    pdf.setFont(font,size)
    draw={"left":pdf.drawString,"right":pdf.drawRightString,"center":pdf.drawCentredString}
    draw[anchor](x,y,str(t))


def line(pdf,x0,y0,x1,y1,w=.75,col=FAINT):
    pdf.setStrokeColor(HexColor(col))
    pdf.setLineWidth(w)
    pdf.line(x0,y0,x1,y1)


def tracks(folder):
    p=Canvas(str(folder/"tracks.pdf"),pagesize=(WIDTH,186),invariant=True)
    f=translate(["++","--"])
    L=f.bits
    def xy(j,w):
        return 39+(WIDTH-121)*j/L,93+.046*w
    for y in [-1500,-750,0,750,1500]:
        a,b=xy(0,y)
        line(p,a,b,xy(L,y)[0],b,.65,FAINT if y else GREY)
        label(p,a-6,b-3,f"{y:+,}" if y else "0","Helvetica",9,GREY,"right")
    for j in [0,1500,3060,3878,L]:
        x=xy(j,0)[0]
        if j in [3060,3878]:
            p.setDash(2,2)
            line(p,x,18,x,166,.6,FAINT)
            p.setDash()
        label(p,x,5,f"{j:,}","Helvetica",9,GREY,"center")
    label(p,39,174,"Change in log base 2 of the value","Helvetica",9,GREY)
    label(p,WIDTH-1,5,"ordinary step","Helvetica",9,GREY,"right")
    for u,color in [(0,ACCENT),(1,MAIN)]:
        x=y=f.start(u)
        v=log2(x)
        points=p.beginPath()
        first=0
        for j in range(L+1):
            w=log2(y)-v
            a,b=xy(j,w)
            if j==0: points.moveTo(a,b)
            else: points.lineTo(a,b)
            if not first and y<x: first=j
            if j<L: y=3*y+1 if y&1 else y//2
        assert first==(0 if u else 3878) and y.bit_length()==(6899 if u else 3877)
        p.setStrokeColor(HexColor(color))
        p.setLineWidth(1.5)
        p.setLineJoin(1)
        p.drawPath(points,stroke=1,fill=0)
        p.setFillColor(HexColor(color));p.circle(a,b,2.45,stroke=0,fill=1)
        label(p,a+7,b+1,"6,899 bits" if u else "3,877 bits","Helvetica-Bold",10,color)
        label(p,a+7,b-11,"odd" if u else "even","Helvetica",9,color)
    a,b=xy(3878,0)
    p.setFillColor(HexColor(ACCENT))
    p.circle(a,b,2.6,stroke=0,fill=1)
    label(p,a+10,b+6,"first drop","Helvetica-Bold",9,ACCENT)
    label(p,xy(3060,0)[0]-9,145,"formula read","Helvetica",9,GREY,"right")
    label(p,52,99,"start","Helvetica",9,GREY)
    p.save()


def points(folder):
    p=Canvas(str(folder/"points.pdf"),pagesize=(WIDTH,113),invariant=True)
    rules=[(["++","--"],"XOR"),(["+.",".+"],"AND")]
    f0=translate(rules[0][0])
    D=f0.dilation
    for j,(rows,caption) in enumerate(rules):
        f=translate(rows)
        assert f.dilation==D
        a,b=f.increments()
        y=74-44*j
        line(p,89,y,438,y,.9,GREY)
        label(p,4,y-3,caption,"Helvetica-Bold",11,INK)
        for u in range(4):
            x=89+349*(f.start(u)-f.base)/(a+b)
            if not j:
                label(p,x,101,"".join(str(u>>i&1) for i in range(2)),"Courier-Bold",11,GREY,"center")
            yes=truth(rows,u)
            _,read=observe(f.start(u),f.bits,f.bits)
            assert read==yes
            color=MAIN if yes else ACCENT
            p.setFillColor(HexColor(color))
            p.circle(x,y,4,stroke=0,fill=1)
            label(p,x,y-17,"late" if yes else "early","Helvetica-Bold",10,color,"center")
    p.save()


def same(folder):
    p=Canvas(str(folder/"same.pdf"),pagesize=(WIDTH,167),invariant=True)
    def xy(step,w):
        return 32+(WIDTH-46)*step/41, 19+5.7*log2(w)
    for b in range(0,21,5):
        a,c=xy(0,2**b)
        line(p,a,c,WIDTH-14,c,.6,FAINT)
        label(p,a-6,c-3,b,"Helvetica",9,GREY,"right")
    for j in [0,5,10,15,20,25,30,33,41]:
        x=xy(j,1)[0]
        label(p,x,4,j,"Helvetica",9,GREY,"center")
    label(p,32,152,"Log base 2 of the value","Helvetica",9,GREY)
    for col,x,name in [(ACCENT,227,"36,208"),(MAIN,300,"36,223"),(GREY,374,"other starts")]:
        line(p,x,155,x+14,155,1.7,col)
        label(p,x+18,152,name,"Helvetica",9,col)
    points={}
    for start in [*range(36209,36223),36208,36223]:
        v=[start]
        for _ in range(41):
            y=v[-1]
            v.append(3*y+1 if y&1 else y//2)
        assert 1 not in v[:-1] and v[-1]==1 and v[33]==256
        points[start]=v
        color={36208:ACCENT,36223:MAIN}.get(start,"#A2B1BC")
        w=.75 if start not in [36208,36223] else 1.6
        for j in range(33):
            line(p,*xy(j,v[j]),*xy(j+1,v[j+1]),w,color)
    a,b=xy(33,256)
    line(p,a,b,*xy(41,1),1.65,INK)
    p.setFillColor(HexColor(INK));p.circle(a,b,2.7,stroke=0,fill=1)
    label(p,a+4,b+8,"meet at 256","Helvetica-Bold",9,INK)
    assert len({v[32] for v in points.values()})>1
    assert [points[j+8][3]-points[j][3] for j in range(36208,36216)]==[1,6,6,36,6,6,6,36]
    p.save()


def build():
    tmp=ROOT/"tmp"/"pdfs"
    tmp.mkdir(parents=True,exist_ok=True)
    folder=ROOT/"output"/"pdf"
    folder.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=tmp) as td:
        work = Path(td)
        for fig in [tracks,points,same]:
            fig(work)
        shutil.copyfile(ROOT/"paper"/"families.tex",work/"families.tex")
        cmd=["tectonic","--keep-logs","families.tex"]
        if "--offline" in sys.argv:
            cmd.insert(1,"--only-cached")
        subprocess.run(cmd,cwd=work,check=True)
        warnings=[line for line in (work/"families.log").read_text(encoding="utf8").splitlines()
                  if any(x in line for x in ["Overfull", "Missing character", "LaTeX Warning"])]
        if warnings:
            print(warnings[:12])
        source=PdfReader(work/"families.pdf")
        out=PdfWriter()
        for i,page in enumerate(source.pages):
            w,h=map(float,(page.mediabox.width,page.mediabox.height))
            buf=BytesIO()
            p=Canvas(buf,pagesize=(w,h),invariant=True)
            line(p,58,h-43,w-58,h-43)
            label(p,58,h-33,"COLLATZ", "Helvetica-Bold",9,MAIN)
            label(p,w-58,h-33,"RAHIL BANTHIA     /     21 DEC 2026", "Helvetica",8.5,GREY,"right")
            line(p,58,43,w-58,43)
            label(p,58,26,"Searching for slow Collatz starts","Helvetica",9,GREY)
            label(p,w-58,26,f"{i+1}   /   {len(source.pages)}","Helvetica",9,GREY,"right")
            p.showPage()
            p.save()
            page=out.add_page(page)
            page.merge_page(PdfReader(buf).pages[0])
            print('Page',i+1)
        out.add_metadata({"/Author":"Rahil Banthia","/Title":"Searching for slow Collatz starts",
                          "/Subject":"Satisfiability, first descent and total height in translated families"})
        out.write(str(folder/"families.pdf"))


if __name__=="__main__":
    build()
