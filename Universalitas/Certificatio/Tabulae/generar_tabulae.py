#!/usr/bin/env python3
"""Tabulae Soberanae, reproducible second edition.
Generates independent SVG plates from equations, not copies of external art.
Original archived SVGs are not overwritten. Python standard library only.
"""
from pathlib import Path
from math import exp, log, sqrt, pi, floor, sin, cos, isqrt
from html import escape
import argparse

GOLD="#c9a65d"
TEAL="#75b8b8"
GRAY="#768594"
PHI=(1+sqrt(5))/2

def text(x,y,s,size=18,anchor="start"):
    return f'<text x="{x:.3f}" y="{y:.3f}" font-size="{size}" text-anchor="{anchor}">{escape(s)}</text>'

def line(x,y,X,Y,color=GRAY,width=1):
    return f'<line x1="{x:.3f}" y1="{y:.3f}" x2="{X:.3f}" y2="{Y:.3f}" stroke="{color}" stroke-width="{width}"/>'

def circle(x,y,r,color=GOLD):
    return f'<circle cx="{x:.3f}" cy="{y:.3f}" r="{r}" fill="{color}"/>'

def plot(f,a,b,X,Y,color=GOLD):
    pts=[]
    for i in range(401):
        t=a+(b-a)*i/400
        pts.append(f'{"L" if i else "M"}{X(t):.3f} {Y(f(t)):.3f}')
    return f'<path d="{" ".join(pts)}" fill="none" stroke="{color}" stroke-width="2.5"/>'

def frame(title,body,caption):
    return ('<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="650" viewBox="0 0 1000 650">'
            '<rect width="1000" height="650" fill="#101b29"/>'
            '<g fill="#e9ddbd" font-family="serif">'
            +text(50,45,"PRINCIPIA · UNIVERSALITAS · QCAL",16)
            +text(50,88,title,32)+line(50,108,950,108,GOLD)
            +body+line(50,550,950,550,GOLD)
            +text(50,579,caption,16)
            +text(50,615,"JMMB · f₀=141.7001 Hz · Ψ_ref=0.999999 · Modelo matemático",14)
            +'</g></svg>\n')

def axes(xmin,xmax,ymax,xlabel,ylabel):
    X=lambda x:100+800*(x-xmin)/(xmax-xmin)
    Y=lambda y:480-310*y/ymax
    body=line(100,480,900,480)+line(100,480,100,170)
    for i in range(6):
        x=xmin+(xmax-xmin)*i/5
        body+=line(X(x),480,X(x),486)+text(X(x),505,f"{x:.2f}",13,"middle")
    for i in range(5):
        y=ymax*i/4
        body+=line(94,Y(y),100,Y(y))+text(88,Y(y)+4,f"{y:.2f}",13,"end")
    return body+text(500,530,xlabel,16,"middle")+text(105,158,ylabel,16),X,Y

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def plates():
    out={}
    b,X,Y=axes(-2,4,5,"v","Escalas transversales")
    b+=plot(lambda v:exp(-v/2),-2,4,X,Y)
    b+=plot(lambda v:PHI*exp(-v/2),-2,4,X,Y,TEAL)
    b+=text(650,190,"exp(-v/2) (oro)",18)+text(650,220,"Φ exp(-v/2) (turquesa)",18)
    out["01_Geometria.svg"]=frame("I · GEOMETRIA",b,"Escala vertical común; densidad de volumen Φe⁻ᵛ.")
    b,X,Y=axes(0,4,60,"v","Potencial V")
    b+=plot(lambda v:.25+exp(v),0,4,X,Y)+plot(lambda v:.25,0,4,X,Y,TEAL)
    b+=text(140,200,"A=1 (oro); A=0 (turquesa)")
    out["02_Garganta.svg"]=frame("II · GARGANTA",b,"V_A=1/4+Aeᵛ; semirrecta ilustrativa, dominio independiente.")
    b,X,Y=axes(0,3.5,35,"v=ln x","x")
    b+=plot(exp,0,3.5,X,Y)
    for p in range(2,34):
        if prime(p):
            x,y=X(log(p)),Y(p)
            b+=circle(x,y,4,TEAL)+text(x+7,y-7,str(p),12)
    out["03_Lux.svg"]=frame("III · LUX",b,"x=eᵛ, nodos ln p incorporados; no derivación física.")
    b,X,Y=axes(0,5,1,"ℓ=r ln p","Peso")
    for p in range(2,floor(exp(5))+1):
        if prime(p):
            for r in range(1,floor(5/log(p))+1):
                ell=r*log(p)
                b+=line(X(ell),Y(0),X(ell),Y(log(p)*exp(-ell/2)),GOLD,1.5)
    out["04_Primus.svg"]=frame("IV · PRIMUS",b,"Impulsos con peso ln(p)/p^(r/2), todos los recorridos ℓ≤5.")
    b,X,Y=axes(-5,5,2,"v","Autocorrelación y energía")
    b+=plot(lambda v:exp(-v*v/4),-5,5,X,Y)
    b+=plot(lambda v:2*(1-exp(-v*v/4)),-5,5,X,Y,TEAL)
    b+=text(500,145,"K (oro); 2(1−K) (turquesa)",16)
    out["05_Memoria.svg"]=frame("V · MEMORIA",b,"Gaussiana normalizada; ambas curvas en la misma escala.")
    b,X,Y=axes(0,100,35,"T","Conteo")
    # Exact staircase for positive half-integer DN frequencies, L=1.
    prev=0
    for k in range(floor(100/pi+.5)):
        edge=(k+.5)*pi
        b+=line(X(prev),Y(k),X(edge),Y(k),GOLD,2)
        b+=line(X(edge),Y(k),X(edge),Y(k+1),GOLD,2)
        prev=edge
    b+=line(X(prev),Y(floor(100/pi+.5)),X(100),Y(floor(100/pi+.5)),GOLD,2)
    b+=plot(lambda t:t/(2*pi)*(log(t/(2*pi))-1),20,100,X,Y,TEAL)
    b+=text(130,140,"DN, L=1 (oro); término principal de Riemann (turquesa)",16)
    out["06_Spectrum.svg"]=frame("VI · SPECTRUM",b,"Comparación con asíntota, no conteo observado de ceros.")
    nodes=["LUX","LOGOS","PRIMUS","MEMORIA","RELATIO","SPECTRUM","UNITATIS"]
    points=[(500+155*cos(-pi/2+i*2*pi/7),330+155*sin(-pi/2+i*2*pi/7)) for i in range(7)]
    b=""
    for i,(x,y) in enumerate(points):
        for X,Y in points[i+1:]:
            b+=line(x,y,X,Y,GRAY,.7)
    for i,(x,y) in enumerate(points):
        angle=-pi/2+i*2*pi/7
        b+=circle(x,y,23,TEAL if i<5 else GOLD)
        b+=f'<text x="{x:.3f}" y="{y+6:.3f}" fill="#101b29" font-size="16" text-anchor="middle">{i+1}</text>'
        b+=text(500+225*cos(angle),330+190*sin(angle),nodes[i],16,"middle")
    b+=circle(500,330,43,"#203044")+text(500,326,"Q_W",25,"middle")+text(500,350,"≥ 0 ?",18,"middle")
    out["07_Unitatis.svg"]=frame("VII · UNITATIS",b,"Esquema de 7 nodos y 21 relaciones; positividad universal abierta.")
    return out

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path(__file__).parent/"EditioSecunda")
    args=parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    for name,data in plates().items():
        (args.out/name).write_text(data,encoding="utf-8",newline="\n")
    print("Generated 7 independent SVG plates in",args.out)

if __name__=="__main__":
    main()
