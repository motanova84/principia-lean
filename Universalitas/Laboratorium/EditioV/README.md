# LABORATORIUM QCAL — EDITIO V
Proyecto José Manuel Mota Burruezo. Referencias de modelo f0=141.7001 Hz y Psi=0.999999. Sin certificación experimental ni patente implícita. Continuidad del código v0.4.

## Inicio
En ordenador local, descomprimir, instalar Python y dependencias con `python -m pip install -r requirements.txt` (PortAudio/controlador del fabricante puede requerir instalación adicional). Ejecutar `python console.py` y abrir http://127.0.0.1:8765. Enumerar, seleccionar interfaz, canales y frecuencia admitidos. Registrar. El servidor solo escucha loopback; no publicar ni reenviar puerto. Ctrl+C para terminar. No genera excitación. Consultar hardware.md. El HTML heredado se encuentra en /legacy. Los resultados nuevos van a runs/.

## Validación física pendiente
No se ha probado hardware ni controladores en el entorno de desarrollo. Requiere comprobar reloj, clipping, pérdida de muestras, interferencias y condiciones de control. La adquisición es por bloques en RAM (20 millones de muestras totales desde consola), no campaña continua ilimitada. Un fallo puede dejar expediente parcial, que debe preservarse como fallido. No conectar sensores sin acondicionamiento. No conectar cargas, red eléctrica ni láseres directamente.

## Holonomías
Introducir 21 fases calibradas de enlaces orientados, orden lexicográfico (0,1)...(5,6), no diferencias algebraicas de siete fases nodales. La suma triangular B a módulo 2π devuelve 15 ciclos. Medir transmisiones dirigidas con referencia común, calibrar retardos, probar reciprocidad y repetir. La estimación física de torsión exige modelo y controles adicionales. No se calcula automáticamente una matriz de transferencia desde grabaciones pasivas.

## Allan y calibración
Introducir promedios fraccionales y_k de frecuencia, muestreo uniforme sin huecos, relativos a patrón independiente. Allan solapada; no se estiman intervalos de confianza. Utilizar calibration.example.json como ficha de instrumento, completar solo con evidencias verificadas. Presupuesto lineal de incertidumbre con covarianzas opcionales, factor de cobertura justificado por calibración. No equivale a acreditación.

## Campaña preregistrada
Editar campaign.example.json antes de la adquisición, ejecutar `python campaign.py freeze campaign.example.json protocol.lock.json`. Depositar el hash en un registro temporal independiente antes de medir. Adquirir observación passive y controles control bajo diseño ciego y aleatorio. Escribir un JSON con lista de rutas de expedientes de control. `python campaign.py evaluate protocol.lock.json observacion_001 controles.json resultado.json`. Comprueba muestras y hashes, aplica el mismo score a todos los registros, obtiene p de rango y Bonferroni. No verifica intercambiabilidad ni independencia ni que excitación esté apagada. La conclusión queda UNVERIFIED_DIAGNOSTIC. No usar inyecciones como evidencia de descubrimiento. El informe de frecuencia/intervalo se contrasta por separado con calibración real.

## Pruebas y láminas
`python verify_v05.py > results.synthetic.json` y `python plates_v05.py`. Resultados y figuras sintéticos. `python acquire.py synthetic --fs 4096 --seconds 10 --channels 7 --out synthetic_run` permite prueba del motor de adquisición sin sensores. Requisitos numéricos convencionales float64; no ventaja cuántica acreditada.

## Derechos y límites
Conservar licencia existente Apache-2.0 y NOTICE del repositorio. Los registros experimentales locales no se publican automáticamente. No introducir datos personales, invenciones inéditas, certificados con información sensible o credenciales en Git público. Acreditación y detección independiente pendientes de laboratorio real.

## Additional integration
`calibrated_links` consumes forward/reverse complex transfer and reference measurements, rejects non-inverse links for the proposed U(1) connection. `verify_integration.py` uses temporary synthetic mock fixtures, never physical evidence. See `acceptance.md` for physical acceptance gates.
