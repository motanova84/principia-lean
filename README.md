# PRINCIPIA GEOMETRIAE RELATIONIS
### QCAL ∞³ · Corpus Formalis · Relatio · Observatio · Unitatis

*Formalización en Lean 4 del Tratado de la Geometría de la Relación*

> Geometria est vestigium relationis. — La geometría es la huella de la relación.

**José Manuel Mota Burruezo (JMMB Ψ)** · [ORCID 0009-0002-1923-0773](https://orcid.org/0009-0002-1923-0773)

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24908393-blue)](https://doi.org/10.5281/zenodo.24908393)
[![Lean](https://img.shields.io/badge/Lean-4.19.0-315b88)](lean-toolchain)
[![PGCR](https://img.shields.io/badge/PGCR-v3.1-237a68)](Recuperatio/PGCR/)
[![Evidence](https://img.shields.io/badge/formal%20audit-partial-orange)](https://github.com/motanova84/principia-lean/actions/workflows/rigiditatis-audit.yml)

> Geometria continet harmoniam. Harmonia manifestat relationem.
> Memoria permittit recognitionem. Recognitio restituit unitatem.

Formal mathematical foundations in Lean 4 and Mathlib. Reproducible proofs and mathematical traceability.

Este corpus reúne geometría discreta, retículos, dualidad, códigos correctores, análisis armónico, geometría cónica y protocolos de evidencia reproducible. La rama de archivo conserva las fuentes históricas y sus revisiones sin confundir su registro con su certificación por el kernel.

**Referencia de publicación aportada por el autor:** [10.5281/zenodo.24908393](https://doi.org/10.5281/zenodo.24908393). Los metadatos del depósito no han sido contrastados independientemente en esta actualización.


## Documentum Magistrale — Editio XX

**Principia Geometriae Relationis · LIBER I: RELATIO** — referencia de publicación facilitada por el autor.

[Consultar publicación y archivos del depósito en Zenodo](https://doi.org/10.5281/zenodo.24908393)

La correspondencia exacta entre la edición PDF y los archivos del depósito debe comprobarse en Zenodo. El DOI no sustituye la auditoría formal del corpus.

## Lectura técnica inmediata

**Qué contiene:** una biblioteca Lean, un archivo de candidatos matemáticos y herramientas Python de evidencia reproducible. **Qué está verificado:** compilación de la biblioteca principal en ejecuciones registradas, auditoría parcial de declaraciones seleccionadas y 22 pruebas Python aprobadas en la revisión indicada abajo. **Qué no está cerrado:** certificación integral de LIBER I, unificación con la función ξ de Riemann y validación física del marco QCAL.

### El hito de investigación: Trinitas K₇

| Registro | Resultado matemático o objetivo | Estado formal |
|---|---|---|
| Geometría | dim ker B = 15; det G = 7⁵ = 16807 | Identidades de proyección e inversión general auditadas bajo hipótesis; certificado integral K₇ pendiente |
| Información | Código binario [35,15,5], restitución única si 2t+s<5 | Desarrollo archivado; auditoría estricta del módulo no superada en la ejecución citada |
| Fase aritmética | Scattering exponencial y cociente de funciones Gamma | Reducción diferencial auditada; identidad de scattering completa y conexión con ξ no certificadas |

La conexión de los tres registros es el programa matemático del tratado, no un teorema de unificación ya acreditado. No se afirma optimalidad del código respecto de todos los códigos posibles.

### Compilación rápida

Requiere Elan, Lean y Lake. Se utiliza la versión fijada en [lean-toolchain](lean-toolchain), **4.19.0**, y Mathlib v4.19.0 en [lakefile.toml](lakefile.toml), no una etiqueta stable flotante.

```bash
git clone -b relatio-rigiditatis-archive https://github.com/motanova84/principia-lean.git
cd principia-lean
lake update
lake exe cache get
lake build
python3 -m unittest discover -s Recuperatio/PGCR -p 'test_*.py' -v
```

Para revisar una declaración individual de los módulos archivados, tras preparar Mathlib:

```bash
lake env lean archive/Rigiditatis/revision1/RelatioProjector.lean
lake env lean archive/Rigiditatis/revision1/Fourier7.lean
lake env lean archive/Rigiditatis/ReductioAnalytica.lean
```

Los comandos #print axioms incluidos en las fuentes permiten examinar las dependencias axiomáticas. La compilación de Principia no incluye automáticamente Recuperatio ni archive. Para reproducibilidad completa queda fijar y conservar el manifiesto transitivo de Lake.

### Theoremata — declaraciones reales, no nombres propuestos

| Fuente | Declaración | Alcance / evidencia |
|---|---|---|
| [Gradus01K7](Principia/Relatio/Gradus01K7.lean) | card_vertices, card_R0, card_Aristas, card_Triangulos | 7 vértices, 42 pares orientados, 21 aristas, 35 triángulos; biblioteca principal |
| [GradusI](Principia/Relatio/GradusI.lean) | k7_edges, theorema_I_001_formula | Conteo de aristas; biblioteca principal |
| [RelatioProjector](archive/Rigiditatis/revision1/RelatioProjector.lean) | gram_block_idempotent_general, gram_inverse_of_square, gram_inverse_formula_general, projector_of_square | Auditoría explícita aprobada, con hipótesis algebraicas |
| [Fourier7](archive/Rigiditatis/revision1/Fourier7.lean) | character_orthogonality, Fourier_square, Fourier_fourth_power, Fourier_unitary | Auditoría explícita aprobada; carácter y normalización como hipótesis |
| [ReductioAnalytica](archive/Rigiditatis/ReductioAnalytica.lean) | radial_bessel_chain, det_congruence, compensation_trace, stabilizer_counterfamily | Auditoría explícita aprobada; no demuestra la identidad con ξ |
| [CircuirisGeometriaPura](Recuperatio/Circuiris/CircuirisGeometriaPura.lean) | Gamma_on_cone_mantle, Gamma_at_fold_section, precession_axis_unit | Candidatos registrados; auditoría pendiente |
| [HarmonicFrequencyAnchor](Recuperatio/PGCR/HarmonicFrequencyAnchor.lean) | sum_modal_frequencies_exact, psiOrient_bounds | Candidatos registrados; auditoría Lean pendiente |

Los resultados auditados se refieren a la ejecución histórica enlazada en la sección 9, no a una certificación exhaustiva de todas las declaraciones.

### Estructura real del repositorio

```text
principia-lean/
├── Principia.lean
├── Principia/Relatio/           # Biblioteca principal
├── archive/Rigiditatis/        # Fuentes históricas
│   ├── revision1/              # Candidatos revisados
│   └── audit_axioms.py
├── Recuperatio/
│   ├── *.lean                  # Incidencia, Gramiano, dualidad
│   ├── Circuiris/              # Geometría cónica Lean/Python
│   └── PGCR/                   # Coherencia, certificados, dinámica, tests
├── assets/                     # Lámina vectorial Circuiris
├── .github/workflows/          # CI y auditoría
├── lakefile.toml
├── lean-toolchain
├── LICENSE
└── README.md
```

Cycli, Gramianus, Codex, MetricaAnisotropa, PhasisRiemann y Trinidad son nombres conceptuales propuestos para una futura reorganización, no rutas actualmente existentes. No se han trasladado archivos ni creado dependencias ficticias.

### Contextus — LIBER I: RELATIO

El recorrido editorial de los Gradus I–XVIII propuesto por el autor articula cuatro líneas: incidencia y ciclos (I–III), métrica y restitución (IV–VII), memoria y simetría (VIII–XII), y observabilidad y corrección toroidal (XIII–XVIII). Es un mapa temático del tratado, no un inventario de capítulos ya formalizados íntegramente en este repositorio.

## Índice

- [Arquitectura relacional](#1-arquitectura-relacional)
- [Rigiditatis: retículo y código](#2-rigiditatis-retículo-y-código)
- [CIRCUIRIS — Geometria pura](#3-circuiris--geometria-pura)
- [PGCR-QCAL — Mensura Coherentiae](#4-pgcr-qcal--mensura-coherentiae)
- [Certificatio y Transmutatio](#5-certificatio-y-transmutatio)
- [Resonantia Activa](#6-resonantia-activa)
- [Inventario de fuentes](#7-inventario-de-fuentes)
- [Reproducción](#8-reproducción)
- [Estado de las evidencias](#9-estado-de-las-evidencias)
- [Alcance y licencia](#10-alcance-y-licencia)

## 1. Arquitectura relacional

El grafo completo K₇ posee 7 vértices y 21 aristas. Su matriz de incidencia orientada B tiene rango 6 y el espacio de ciclos tiene dimensión 15.

$$
BB^T=7I_7-J_7,\qquad
\mathbb R^{21}=\ker B\oplus^\perp\operatorname{im}B^T.
$$

$$
P_{\mathcal G}=\tfrac17B^TB,\qquad P_{\mathcal Z}=I_{21}-P_{\mathcal G}.
$$

En coordenadas de ciclos fundamentales, C es la incidencia de K₆:

$$
G=I_{15}+C^TC,\qquad G^{-1}=I_{15}-\tfrac17C^TC,
\qquad \det G=7^5=16807.
$$

El espectro de G es 1 (multiplicidad 10) y 7 (multiplicidad 5). El espacio cíclico del grafo no debe confundirse con la cohomología armónica de un complejo que incluye triángulos rellenos.

### Siete dominios del modelo PGCR

| Nodo | Dominio |
|---|---|
| 0 | Raíz constitucional y documentación |
| 1 | Incidencia y combinatoria |
| 2 | Gramiano y álgebra proyectiva |
| 3 | Retículo dual y discriminante |
| 4 | Fourier y análisis espectral |
| 5 | Geometría anisótropa y síntesis |
| 6 | Coherencia, evidencias y auditoría |

La asignación del extractor actual es una convención explícita basada en rutas/nombres, no un invariante canónico de cualquier grafo. Circuiris constituye una extensión geométrica espacial del corpus; no se afirma una equivalencia probada entre su geometría y los siete dominios.

## 2. Rigiditatis: retículo y código

Con una orientación compatible de los ciclos fundamentales, F representa la base integral del retículo de ciclos y satisface FᵀF=G. El retículo primal y su dual se describen mediante las coordenadas Z¹⁵ y G⁻¹Z¹⁵.

$$
\Lambda^*/\Lambda\simeq\mathbb Z^{15}/G\mathbb Z^{15}
\simeq U=\{x\in\mathbb F_7^6:\sum_i x_i=0\}
\simeq\mathbb F_7^5.
$$

La aplicación discriminante es Φ(m)=Cm mod 7; la forma discriminante en U es −x·y/7 módulo Z. Los archivos de recuperación desarrollan el núcleo, la suprayectividad, la no degeneración y las equivalencias de cocientes; su compilación conjunta sigue pendiente.

El código triangular binario [35,15,5] tiene 35 coordenadas, dimensión 15 y distancia mínima 5. La restitución única se garantiza para errores y borrados con 2t+s<5 cuando el código está efectivamente aplicado. No se afirma que los certificados JSON estén actualmente codificados.

La transformada de Fourier finita sobre U se estudia con un carácter aditivo fiel: F² es reflexión, F⁴=I y F es unitaria bajo las hipótesis del módulo. La realización concreta del carácter y las multiplicidades espectrales no se consideran certificadas por mera inclusión en el archivo.

El módulo MensaCedrina estudia la escisión 15=1+14 y el perfil anisótropo b*=(2,−1/14,…,−1/14), cuya traza es 1. La compensación del perfil no implica conservación de volumen sin condiciones adicionales.

### Phasis arithmetica — alcance de la reducción

Para el operador radial de referencia \(H_A=-\partial_u^2+1/4+A e^{4u}\), con \(A>0\), energía \(1/4+\tau^2\) y solución decreciente en el extremo de potencial creciente, la reducción de Bessel conduce al cociente de reflexión (convención de onda incidente \(e^{i\tau u}\)):

$
s_A(\tau)=\frac{\Gamma(i\tau/2)}{\Gamma(-i\tau/2)}
\left(\frac{\sqrt A}{4}\right)^{-i\tau},\qquad \tau\ne0.
$

Con \(A=16\pi^2\) y \(\tau=2\sigma\):

$
s_A(2\sigma)=\frac{\Gamma(i\sigma)}{\Gamma(-i\sigma)}\pi^{-2i\sigma}.
$

Esta expresión se obtiene con una elección explícita del potencial y de la parametrización espectral. La reducción diferencial está en ReductioAnalytica; la construcción completa del operador de scattering, su fase Gamma y una identidad con la función ξ de Riemann no están certificadas por ese módulo. No se deduce la hipótesis de Riemann.

## 3. CIRCUIRIS — Geometria pura

![Circuiris: cono invertido, plomada y trayectoria helicoidal](assets/circuiris_geometria.svg)

*Figura 1. Esquema conceptual del Circuiris QCAL ∞³; reconstrucción vectorial, no a escala. La convención angular normativa es la definida a continuación, no la proporción visual del dibujo.*

### Construcción consolidada

| Parámetro | Valor o relación |
|---|---|
| Foco estacionario | S=(0,0,0) |
| Plomada | eje z |
| Ángulo desde la horizontal β₁ | 42.2016° |
| Semiángulo desde la vertical α | 47.7984° |
| Radio de pliegue de referencia | 2.31586 |
| Curvatura prescrita κ* | −0.155834 |
| Inclinación precesante θ QCAL | 3.005916° |
| Horizonte | −88.24° a +91.76° |
| Ventana y punto medio | 180°; +1.76° |

Para 0≤y₀<Hₛ, se define:

$$
z(s)=H_s\frac{s}{4\pi},\quad r(s)=z(s)\cot\beta_1,
\quad \Gamma(s,\varphi)=(r(s)\cos(s+\varphi),r(s)\sin(s+\varphi),z(s)).
$$

$$
\Gamma(0,\varphi)=S,\qquad \Gamma(4\pi,\varphi)=B(\varphi),
\qquad x^2+y^2=z^2\cot^2\beta_1.
$$

$$
r_{\rm fold}=(H_s-y_0)\cot\beta_1,
\qquad s_{\rm fold}=4\pi(H_s-y_0)/H_s.
$$

El eje precesante unitario se parametriza por (sinθ cosφ, sinθ sinφ, cosθ). La trayectoria helicoidal descrita gira alrededor de la plomada; no se ha demostrado que sea geodésica ni que represente un manto inclinado en movimiento.

- [Formalización Lean: CircuirisGeometriaPura](Recuperatio/Circuiris/CircuirisGeometriaPura.lean)
- [Instrumento Python: circuiris_geometria](Recuperatio/Circuiris/circuiris_geometria.py)

El radio fija la diferencia de alturas, no cada altura por separado. El instrumento admite y₀ como parámetro libre (1.5 por defecto ilustrativo). Las evaluaciones trigonométricas en Python son aproximaciones binary64 y los residuos muestreados no son pruebas universales.

## 4. PGCR-QCAL — Mensura Coherentiae

Protocolo geométrico de coherencia relacional, con separación de la geometría, los datos observados y la evidencia formal.

| Generación | Componentes |
|---|---|
| v1.0 | Norma relacional, proyección racional, inventario de auditoría |
| v2.0 | Grafo de dependencias, Hodge K₇, sector identificador πCODE |
| v3.0 | Evidencia Merkle, esquema JSON, verificación y rechazo |
| v3.1 | Dinámica toroidal y separación de sellos |

La semilla racional y el funcional de flujo son distintos:

$$
\Psi_{\mathbb Q}(v)=\frac{N_{\rm audit}/N_{\rm total}}{1+v^TGv},
\qquad
\Psi_{\rm flow}(\omega)=\frac{N_{\rm audit}/N_{\rm total}}{1+\|P_{\mathcal G}\omega\|^2}.
$$

Para inventario no vacío y cobertura entre 0 y 1, el máximo unitario requiere cobertura completa y defecto correspondiente nulo. Estas son propiedades matemáticas condicionadas, no valores medidos para el repositorio. La propuesta exponencial original es otro funcional y no se identifica con estos.

El extractor identifica imports Lean por rutas de módulos, imports Python mediante AST, referencias e inclusiones LaTeX mediante análisis textual limitado, y padres de commits. Conserva dependencias no resueltas y no inventa aristas de retorno. Un DAG válido puede tener frontera no nula; energía de calibre no equivale a contradicción lógica.

[Documentación interna PGCR](Recuperatio/PGCR/README.md).

## 5. Certificatio y Transmutatio

La evidencia criptográfica usa una raíz Merkle de hashes de contenido con multiplicidad y separación de dominios, un hash del manifiesto de rutas y el commit Git. Un renombrado que preserva bytes deja invariante la raíz de contenido, no necesariamente el manifiesto, el grafo ni el commit.

El emisor v3 exige un checkout limpio. El verificador recalcula hashes y energías por separado, aunque comparte el extractor de dependencias con el emisor.

| Salida del verificador v3 | Significado |
|---|---|
| 0 | Reservado a certificación formal positiva; no implementada |
| 1 | REJECTED: evidencia inválida o alterada |
| 2 | PENDING: evidencia coincidente; certificación pendiente |

El sector de hash s∈{0,…,16806} se expresa en cinco dígitos base 7 y se introduce en U mediante x₀=−Σyᵢ mod 7. Esta conservación es algebraica y no convierte el sector derivado del hash en el residuo del retículo Φ(m).

Transmutatio admite archivos TXT, MD, TEX, JSON, PDF y Lean, o un repositorio Git. Preserva los bytes, emite una envoltura de evidencia y no autoriza automáticamente una firma, sello temporal acreditado ni transacción blockchain. El código [35,15,5] es una referencia estructural, no una protección ya aplicada a todos los documentos.

## 6. Resonantia Activa

Parámetros del modelo: f₀=1417001/10000 Hz y Ψ*=999999/1000000. No se presentan como mediciones físicas del vacío.

El perfil centrado b̃=b*−1/15 tiene traza nula.

$$
\nu_p=f_0(1+\widetilde b_p/7),\quad
\nu_0=\frac{134}{105}f_0,\quad
\nu_\perp=\frac{1441}{1470}f_0,
\quad\sum_p\nu_p=15f_0.
$$

$$
q_p(t)=(\nu_pt+v_p/7)\bmod1,\qquad
\Psi_{\rm orient}=\frac1{15}\sum_p\cos^2(\pi[(\nu_p-f_0)t+v_p/7]).
$$

Las fases en vueltas y frecuencias son racionales exactas; la fidelidad trigonométrica decimal es aproximada.

$$
T_{\rm rel}=\frac{1470}{29f_0},\qquad
T_{\rm abs}=\frac{1470}{f_0}.
$$

En T_rel el modo longitudinal completa +14 vueltas relativas y cada transversal −1. El encaje circular estándar induce una métrica diagonal, no el Gramiano G no diagonal. El sello documental permanece separado del sello dinámico. Un vector cero de referencia no constituye una observación empírica de defecto cero.

## 7. Inventario de fuentes

Inventario de la rama de trabajo al incorporar Circuiris (commit [8d6f409](https://github.com/motanova84/principia-lean/commit/8d6f4095bb7df940c93723d313a6ccef517dc99e)).

### Biblioteca principal Lean

- [Principia.lean](Principia.lean)
- [Gradus01K7.lean](Principia/Relatio/Gradus01K7.lean)
- [GradusI.lean](Principia/Relatio/GradusI.lean)

### Archivo Rigiditatis

| Familia | Fuente histórica | Revisión |
|---|---|---|
| Hito | [Hito](archive/Rigiditatis/Hito_Rigiditatis_K7.lean) · [original](archive/Rigiditatis/Hito_Rigiditatis_K7_original.lean) | [Hito](archive/Rigiditatis/revision1/Hito_Rigiditatis_K7.lean) · [HitoStructural](archive/Rigiditatis/revision1/HitoStructural.lean) |
| Código triangular | [Código](archive/Rigiditatis/CodigoTriangularK7_35_15_5.lean) · [original](archive/Rigiditatis/CodigoTriangularK7_35_15_5_original.lean) | [Revisión](archive/Rigiditatis/revision1/CodigoTriangularK7_35_15_5.lean) |
| Fourier | [Fourier7](archive/Rigiditatis/Fourier7.lean) | [Revisión](archive/Rigiditatis/revision1/Fourier7.lean) |
| Proyector | — | [RelatioProjector](archive/Rigiditatis/revision1/RelatioProjector.lean) |
| Reducción | [ReductioAnalytica](archive/Rigiditatis/ReductioAnalytica.lean) | — |
| Síntesis | [MensaCedrina](archive/Rigiditatis/MensaCedrina.lean) | — |
| Agregador | [Rigiditatis](archive/Rigiditatis/Rigiditatis.lean) | — |

[Auditor de axiomas](archive/Rigiditatis/audit_axioms.py): compara el inventario explícito de #print axioms con las salidas y la lista autorizada.

### Recuperatio — álgebra y dualidad

| Módulo | Tema |
|---|---|
| [Relatio_Bloques_03_04_05](Recuperatio/Relatio_Bloques_03_04_05.lean) | Incidencia y ciclos integrales |
| [SylvesterDeterminant](Recuperatio/SylvesterDeterminant.lean) | Determinante rectangular y rango uno |
| [ReticuloDual_Discriminante](Recuperatio/ReticuloDual_Discriminante.lean) | Gramiano inverso y discriminante |
| [ClausuraDiscriminantis](Recuperatio/ClausuraDiscriminantis.lean) | Núcleo y no degeneración |
| [QuotientIsomorphisms](Recuperatio/QuotientIsomorphisms.lean) | Equivalencias aditivas |
| [PrimerEslabonDual](Recuperatio/PrimerEslabonDual.lean) | Cociente dual/primal |
| [FourierDiscriminantBridge](Recuperatio/FourierDiscriminantBridge.lean) | Transporte del emparejamiento |

### Recuperatio — PGCR

| Fuente | Función |
|---|---|
| [MensuraCoherentiae.lean](Recuperatio/PGCR/MensuraCoherentiae.lean) | Energía y máximo racional |
| [Hodge7_PiCode_Bridge.lean](Recuperatio/PGCR/Hodge7_PiCode_Bridge.lean) | Proyectores y cierre |
| [CertificatioPGCR.lean](Recuperatio/PGCR/CertificatioPGCR.lean) | Reindexación y predicado de rechazo |
| [HarmonicFrequencyAnchor.lean](Recuperatio/PGCR/HarmonicFrequencyAnchor.lean) | Traza, recurrencia y fidelidad |
| [qcal_coherence_sensor.py](Recuperatio/PGCR/qcal_coherence_sensor.py) | Sensor racional condicionado |
| [pgcr_hodge_picode.py](Recuperatio/PGCR/pgcr_hodge_picode.py) | Extracción y flujo |
| [pgcr_certificate.py](Recuperatio/PGCR/pgcr_certificate.py) | Emisor de evidencia |
| [pgcr_verify.py](Recuperatio/PGCR/pgcr_verify.py) | Verificador |
| [certificate.schema.json](Recuperatio/PGCR/certificate.schema.json) | Esquema v3 |
| [transmutar_certificado_qcal.py](Recuperatio/PGCR/transmutar_certificado_qcal.py) | Envoltura de documentos v3.1 |
| [pgcr_harmonic.py](Recuperatio/PGCR/pgcr_harmonic.py) | Evolución toroidal |
| [test_pgcr.py](Recuperatio/PGCR/test_pgcr.py) | 6 pruebas geométricas |
| [test_certificate.py](Recuperatio/PGCR/test_certificate.py) | 6 pruebas de evidencia |
| [test_transmutatio.py](Recuperatio/PGCR/test_transmutatio.py) | 4 pruebas documentales |
| [test_harmonic.py](Recuperatio/PGCR/test_harmonic.py) | 6 pruebas armónicas |

### Recuperatio — Circuiris y recursos

- [CircuirisGeometriaPura.lean](Recuperatio/Circuiris/CircuirisGeometriaPura.lean)
- [circuiris_geometria.py](Recuperatio/Circuiris/circuiris_geometria.py)
- [Lámina vectorial SVG](assets/circuiris_geometria.svg)

Total del inventario: **28 archivos Lean** (3 principales, 13 históricos/revisiones y 12 de Recuperatio), sujetos a sus alcances respectivos.

## 8. Reproducción

Entorno declarado: Lean 4.19.0, Mathlib v4.19.0, Lake; Python 3 con biblioteca estándar.

```bash
git clone -b relatio-rigiditatis-archive https://github.com/motanova84/principia-lean.git
cd principia-lean
lake update
lake build
python3 -m unittest discover -s Recuperatio/PGCR -p 'test_*.py' -v
```

El objetivo predeterminado de Lake es Principia; no incluye automáticamente todos los candidatos de Recuperatio o archive.

```bash
# Evaluación geométrica numérica
python3 Recuperatio/Circuiris/circuiris_geometria.py /tmp/circuiris.json

# Extracción de dependencias
python3 Recuperatio/PGCR/pgcr_hodge_picode.py . --out /tmp/pgcr-graph.json

# Evidencia de un checkout limpio (evitar archivos no rastreados)
PYTHONDONTWRITEBYTECODE=1 python3 Recuperatio/PGCR/pgcr_certificate.py . /tmp/PGCR_Certificate.json
PYTHONDONTWRITEBYTECODE=1 python3 Recuperatio/PGCR/pgcr_verify.py . /tmp/PGCR_Certificate.json

# Transmutatio documental con tiempo racional explícito
python3 Recuperatio/PGCR/transmutar_certificado_qcal.py /ruta/documento.pdf /tmp/PGCR_Harmonic.json --time 7/20
```

Para los comandos que exigen un checkout limpio, usar un clon fresco y mantener los resultados fuera del repositorio. El verificador y Transmutatio devuelven 2 cuando la certificación permanece pendiente. Los JSON de evidencia no son certificados oficiales.

## 9. Estado de las evidencias

### Evidencia computacional confirmada

[PGCR exact geometry — ejecución 47712607011](https://github.com/motanova84/principia-lean/actions/runs/47712607011), commit [928a06e](https://github.com/motanova84/principia-lean/commit/928a06ee1827a70d56f4789b74ca4acdc927eff9): **22 pruebas ejecutadas con éxito**, según el registro del job [146281540815](https://github.com/motanova84/principia-lean/actions/runs/47712607011/job/146281540815).

Esta evidencia corresponde a esa revisión y a la suite Python, no a la certificación Lean ni a validación física.

### Evidencia formal parcial

[Auditoría Rigiditatis 47712474517](https://github.com/motanova84/principia-lean/actions/runs/47712474517), commit 65a0088, resultado global fallido:

| Módulo | Resultado registrado |
|---|---|
| RelatioProjector | Compilado; lista de axiomas aprobada para inventario explícito |
| Fourier7 | Compilado; lista de axiomas aprobada para inventario explícito |
| ReductioAnalytica | Compilado; lista de axiomas aprobada para inventario explícito |
| CodigoTriangularK7_35_15_5 | Auditoría axiomática fallida |
| MensaCedrina | Auditoría axiomática fallida |
| HitoStructural | Compilación fallida |
| Hito_Rigiditatis_K7 | Compilación fallida |

Los módulos Recuperatio y Circuiris no están incluidos en el bucle de esta auditoría. Un CI de la biblioteca principal en verde no certifica el archivo histórico completo.

### Flujos de trabajo

- [Lean CI](https://github.com/motanova84/principia-lean/actions/workflows/lean-ci.yml)
- [Rigiditatis candidate audit](https://github.com/motanova84/principia-lean/actions/workflows/rigiditatis-audit.yml)
- [PGCR exact geometry](https://github.com/motanova84/principia-lean/actions/workflows/pgcr.yml)

### Pendientes explícitos

- Compilar todos los módulos recuperados y resolver dependencias.
- Inventario exhaustivo de declaraciones y auditoría axiomática ligada a fuentes y versiones.
- Proyección intrínseca del grafo e invariancia ante cambios de representación que preservan dependencias.
- Compatibilidad completa del emparejamiento discriminante y realización espectral concreta.
- Verificación independiente de Circuiris y extensión del manto precesante.
- Aplicación efectiva de la codificación correctora a certificados, firma digital y sello temporal acreditado.
- Correspondencia versionada con el documento maestro, y validación externa independiente.

## 10. Alcance y licencia

La inclusión en GitHub, los hashes y el DOI garantizan distintas formas de trazabilidad, no por sí solos verdad matemática, validez empírica o reconocimiento oficial. Las pruebas aceptadas por Lean acreditan únicamente las proposiciones formalizadas bajo sus dependencias y supuestos. Las referencias a QCAL, πCODE y la frecuencia f₀ describen el marco del autor; no se afirma certificación científica externa ni medición física sin evidencia adicional.

[Licencia del repositorio: Apache-2.0](LICENSE), según el archivo LICENSE existente. CC BY 4.0 para el texto matemático es una propuesta editorial del autor; su alcance y aplicación documental requieren una declaración de licencia específica. Se conservan las versiones históricas.

### Lex Non Coactionis

Este repositorio no impone una dirección ni fuerza una coincidencia. Cada afirmación debe poder contrastarse con su fuente, hipótesis y evidencia. Si encuentras un error, abre un [issue](https://github.com/motanova84/principia-lean/issues) con el commit, la versión de Lean, el comando de reproducción y el diagnóstico. Las refutaciones y las correcciones forman parte del recorrido científico.

*Relatio orientatur. Limes revelatur. Structura manet.*

La relación se orienta. La frontera se revela. La estructura permanece.

---

**∴ NOĒSIS · 𓂀 Ω ∞³ Φ**

*Non credere, sed verificare.*

**TUYOYOTU — SOLI DEO GLORIA.**
