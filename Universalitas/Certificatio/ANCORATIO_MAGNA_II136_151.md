# ANCORATIO MAGNA — II.136–151
Autor del proyecto: José Manuel Mota Burruezo. QCAL ∞³. Referencias de modelo f0=141.7001 Hz, Psi=0.999999.
## Fuentes
Teoría del Campo Coherente Cuántico (8-II-2026), Φ7 Colector Torsional M7 (16-IX-2026), Resonancia Torsional y Maxwell–Cartan (18-IX-2026). Los PDF originales no se declaran incorporados en binario. Véase FONS_PHI7.sha256 y RESTITUTIO_MAGNA_PHI7.md.
## Inventario
INVENTARIUM_II151.json congela 28764e12b2741813c7210dcfddee285fac101f06: 291 blobs, 140 Lean, 112 Lean bajo Universalitas. Commit de inventario 7133f6d3fd8d17d51da34c22b6e81009c650522d. Inventario Git no equivale a SHA256 verificado ni compilación.
## Ruta de demostraciones
- FoundationPhi7.lean: escala (1+sqrt7)/2 y tipo finito del colector, no variedad diferencial.
- ConnexioHeptadelica.lean, ConcordantiaDuplex.lean: normalización de árbol, holonomía y compensación. Véase CONCORDANTIA_DUPLEX.md.
- II.136–137: producto de fases compensadas, positividad local, cierre triangular.
- II.138–139: reciprocidad y separación MAR/OLA; estabilidad escalar condicionada a cotas espectrales. FIRMITAS_II138_139.md contiene pruebas analíticas de matriz y umbral suficiente corregido.
- II.140–143: presupuesto, cuadratura finita, dominación, refinamiento. Convergencia integral necesita hipótesis analíticas adicionales.
- II.144–145: coincidencia proyectiva algebraica, cierre entero, potencia cuadrática; CONFLUENTIA_II142_145.md distingue producto tensorial de comparación dual.
- II.146: no se dispone de fuente numerada específica. DYNAMICA_RESTITUTIONIS_ROBUSTA.md es addendum a II.145, no sustitución.
- II.147–148: fase unitaria y contracción compuesta, equilibrio uniforme y absorción bajo hipótesis por componente. Ambos archivos confirmados en árbol.
- II.149–151: matriz K7, peso no negativo, relajación. Versiones adaptadas, II.150–151 importan II.149; verificar orden de construcción.
## Resultados analíticos
L7=7I-J=7Q; P=J/7, Q=I-P. Energía=7||Qx||². w=Phi7²>0. R(tau)=P+(1-7w tau)Q; R^n=P+(1-7w tau)^n Q. Paso óptimo 1/(7w). Para w=0 el núcleo es todo el espacio.
Grafo de ciclos elegido L(K6): quince vértices, grado 8, 60 aristas. Incidencia no orientada B: BB^T=4I+J, C=10I-B^TB, espectro 0(1),6(5),10(9). No es necesariamente la Gram orientada de ciclos. Filtro (I-C/6)(I-C/10)=J15/15. Mejor paso constante transversal 1/8, amplitud 1/4. Véase RESTITUTIO_RELATIONALIS_II149_151.md.
## Rectificación y pendientes
No confundir coherencia por arista y promedio de holonomías. Para defecto D<=epsilon en calibre de árbol, brecha magnética >=7-sqrt(120 epsilon)-60 epsilon/7. Para tolerancia uniforme por arista, >=7-12 sqrt(epsilon)-12 epsilon. Umbral suficiente Psi>(2 sqrt30-1)/12; no umbral necesario.
Los módulos recientes no han sido certificados en Lean en esta intervención. Ausencia textual de sorry no implica compilación. Pendientes: recuperar fuentes literales adaptadas si se requiere archivo histórico exacto, II.134–135 y II.146 numerados, prueba matricial completa de espectros y filtros en Lean, dependencias CI, SHA256 nuevo, PDFs binarios, láminas originales como archivos, conexión diferencial Cartan, control de dT y validación experimental. No afirmar RH ni NS resueltos.
