# Mapa de la obra

Figura de la portada: el mapa del corpus *Obras completas de Oscar Riveros*. El objeto
central es `U(F)` (la región prohibida); de él cuelgan cinco lenguajes de representación
(máscara binaria, cubos disjuntos, divisor primo, Walsh–Fourier, medida y volumen), dos
elevaciones (HESS, tensores), un puente (`log₂`: parcial ↔ total) y dos ramas (Física
riveriana, Computación clónica).

| fichero | qué es |
|---|---|
| `mapa-es.tex` / `mapa-en.tex` | la figura en TikZ (fuente, comentada con la trazabilidad de cada rama) |
| `standalone-es.tex` / `standalone-en.tex` | envoltorio `standalone` para compilarla sola |
| `mapa-es.pdf` / `mapa-en.pdf` | la figura compilada |
| `mapa-es.png` / `mapa-en.png` | imagen para el README (200 ppp) |

Regenerar (necesita LaTeX con TikZ y `pdftoppm`):

```bash
pdflatex standalone-es.tex && pdftoppm -png -r 200 -singlefile standalone-es.pdf mapa-es
pdflatex standalone-en.tex && pdftoppm -png -r 200 -singlefile standalone-en.pdf mapa-en
```

Las dos ramas añadidas respecto del mapa original del corpus (`riveros_obras_completas`)
llevan, en el propio `.tex`, la lista de teoremas de esta biblioteca que las realizan
(`Riveros.Fisica.*` y `Riveros.Clonic.*`).
