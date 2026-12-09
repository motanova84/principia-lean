# SOCCULUS M7 — El zócalo
Autor del proyecto: José Manuel Mota Burruezo. QCAL ∞³.
## Definición
Phi=(1+sqrt(5))/2; M7=(1+sqrt(7))/2. M7 no es el número áureo clásico ni se identifica automáticamente con un espacio topológico de siete nodos.
## Identidades
Phi²-Phi=1; M7²-M7=3/2. M7^-1=(2/3)(M7-1); M7=1+(3/2)M7^-1. Conjugado algebraico M7'=(1-sqrt(7))/2=1-M7; suma 1 y producto -3/2. M7^-2=(4/9)(5/2-M7). Diferencia M7-Phi=1/(sqrt(7)+sqrt(5)). (M7-Phi)(M7+Phi-1)=1/2.
## Familia
M(d)=(1+sqrt(d))/2 para d>=0. M(d)^2-M(d)=(d-1)/4. Para d>1, M(d)=1+(d-1)/(4M(d)). d=5 y d=7 son casos exactos de una familia; seleccionar d=7 como zócalo es una decisión del autor.
## Geometría propuesta, no derivada
Para C>0, g_C=diag(exp(-v),1,C² exp(-v)); det=C² exp(-2v); volumen C exp(-v); localmente K=-1/4, independiente de C. Si coordenadas toroidales de periodo 2pi, A_mn(C)=m²+C^-2 n². Sustituir C=Phi por C=M7 reduce el término n²/C² y aumenta la escala transversal z. No implica identidad espectral con ceros de Riemann ni una interpretación física verificada. No se modifican las métricas históricas. Falta precisar qué condición geométrica del zócalo exige M7, en lugar de escogerlo por definición.
## Formalización
[SocculusM7.lean](../SocculusM7.lean), commit ffcb8bcbb5a399ad2ece9fb81658e8a89c33054d. Candidato sin compilación verificada. Las identidades adicionales de familia y comparación son resultados algebraicos documentados, no certificados aún en Lean.
