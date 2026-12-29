# Riveros

**Formalización en Lean 4 de las Obras de Oscar Riveros.**

Biblioteca de matemática formal verificada por el núcleo de Lean 4: sin `sorry`, sin
axiomas añadidos, sin dependencias (sólo el núcleo `Init`; **no** requiere Mathlib).

![Mapa de la obra](figures/mapa-es.png)

*Versión en inglés de la figura: [`figures/mapa-en.png`](figures/mapa-en.png).*

| métrica | valor |
|---|---|
| módulos | 40 |
| líneas de Lean | 22 669 |
| teoremas y lemas | 1 250 |
| definiciones | 373 |
| declaraciones auditadas con `#print axioms` | 1 352 (los 1 250 teoremas/lemas + 102 definiciones) |
| axiomas que aparecen | `propext`, `Classical.choice`, `Quot.sound` (los tres estándar de Lean) |
| toolchain | `leanprover/lean4:v4.37.1` |
| dependencias | ninguna (`Init`) |
| licencia | propietaria, todos los derechos reservados ([`LICENSE.txt`](LICENSE.txt)) |

Cifras medidas el 2026-12-29: `lake build` exit 0 (85 jobs, 25 s desde cero),
`verify/check_axioms.lean` exit 0 con 0 `sorryAx`.

> **Nota de alcance.** Todo lo de `Riveros/` compila con `lake build` y sólo usa `Init`.
> El directorio `analitico/` —la parte del tratado *Fisica Riveriana* que necesita `ℝ`,
> derivadas e integrales— **sí** requiere Mathlib y queda **fuera** de `lake build`; ver
> [`analitico/README.md`](analitico/README.md).

---

## Uso

El repositorio es **privado** y el código es **propietario** (ver [Licencia](#licencia)):
el acceso exige credenciales (SSH o un token de acceso personal) y el uso, la distribución
o la modificación exigen permiso escrito del titular. Para quien tiene ese permiso, dos
formas de usarlo desde otro proyecto Lean:

```bash
# 1) copia local (recomendado si no hay credenciales configuradas en Lake)
git clone https://github.com/maxtuno/Riveros.git ../Riveros
```

```toml
# 2) lakefile.toml del consumidor, apuntando a esa copia
[[require]]
name = "riveros"
path = "../Riveros"
```

Si Lake tiene credenciales, `git = "https://github.com/maxtuno/Riveros.git"` funciona en
lugar de `path`.

```lean
import Riveros

#check @Riveros.SAT.mask_testBit   -- (mask n p).testBit (pos a) = p a
#check @Riveros.SAT.cov_trace      -- Cov(trace F) = U(F)
#check @Riveros.Cx.verLang_inNP    -- SAT ∈ NP
#check @Riveros.Cx.rowOK_iff       -- una fila válida del tableau es exactamente encCfg
#check @Riveros.Fisica.detG_simplecial
#check @Riveros.Clonic.wval_inj
```

El consumidor necesita la misma toolchain (`leanprover/lean4:v4.37.1`, fijada en
`lean-toolchain`): `elan toolchain install leanprover/lean4:v4.37.1`.

## Verificación reproducible

```bash
lake build                                # 40 módulos + raíz → 85 jobs, exit 0
lake env lean verify/check_axioms.lean    # 1 352 #print axioms, exit 0
lake env lean verify/verify_cubediff.lean # barrido exhaustivo de CubeDiff, exit 0
```

- `check_axioms.lean` imprime una línea por declaración. Éxito = exit 0 y **ninguna** línea
  con `sorryAx`; los únicos axiomas que pueden aparecer son `propext`,
  `Classical.choice` y `Quot.sound` (1 253 declaraciones dependen de alguno; 99 de ninguno).
- `verify_cubediff.lean` comprueba con `#eval` la cobertura y la disjunción de `cubeDiff`
  para **todos** los pares de patrones con `n = 1..4` (9, 81, 729, 6 561 pares) y la cota de
  tamaño de la diferencia. Éxito = exit 0 y ningún par con fallos distintos de 0.
- Higiene (comprobada quitando comentarios): 0 `sorry`, `admit`, `native_decide`, `unsafe`,
  `partial`, `axiom`, `implemented_by`, `extern`, `set_option`, `#eval` en los 40 módulos.
- `lake build` emite 197 avisos de estilo (deprecaciones `if_pos`/`if_neg` y argumentos
  `simp` sin usar, todos en módulos tempranos): deuda de estilo, no toca enunciados ni
  axiomas.

## Qué hay

| grupo | módulos | contenido |
|---|---|---|
| **Ecuación SAT** | `SATEquation`, `ClauseMask`, `Parity`, `CubeVolume`, `Cubes`, `MaskAlgebra` | `mask` (el entero de la Ecuación SAT), `mask_testBit` (unicidad), `#SAT = 2ⁿ − popcnt S(F)`, forma cerrada de la máscara de cláusula, Thue–Morse, cota inferior DSOP de la paridad |
| **Subcubos y DSOP** | `CubeDiff`, `AddCube`, `CubeInter`, `Witness`, `Dsop`, `Contain`, `Query`, `Dfcnf` | `cubeDiff`/`addCube` (Teo. 4.1), testigo voraz y su coste (Prop. 4.2), COVERTRACE es una DSOP exacta (Teo. 7.3), dualidad DSOP ⇔ DF-CNF (Teo. 4.3), verificador de DSOP |
| **Fourier y HESS** | `Walsh`, `Hess`, `FourierSparsity`, `Affine`, `AffineGen` | transformada de Walsh–Hadamard y Parseval sobre `Int`, identidad de Fourier de una cláusula, espectro exacto de un cubo (`2^{k(p)}`), Teo. 3.4 para sistemas lineales arbitrarios |
| **Complejidad** | `Complexity`, `Encoding`, `SatVerifier`, `ComplexityClosure`, `ComplexityInter` | máquina de pila de coste unitario (`St`, `Op`, `Prog`, `run`, `cost`), clases P/NP/coNP y reducciones, `CNF ↔ Word`, **`SAT ∈ NP`** (`verLang_inNP`), cierre de P por ∩, ∪ y complemento bajo la disciplina `noSwap` |
| **Cook–Levin** (en curso) | `Machine`, `CompileMachine`, `Config`, `Tableau`, `Circuit`, `Builder`, `Trans`, `Mux`, `Dispatch`, `Branch`, `BranchMux`, `BranchTape` | etapas 1–4b-4: control explícito y paso local (`flat_exec`), configuración como vector de bits, `rowOK_iff`, circuitos y Tseitin (`tseitin_sat_iff`), mux unario (`muxGates_val`), despacho (`dispatch_row`) y **28 de las ramas `doOp`** con su teorema de corrección (`asgGates_spec`, `branch_generic`, `branch_at`, `branch_zones`, `readGates_val`) |
| **Física riveriana** | `FisicaSelector`, `FisicaFases`, `FisicaCierre` | salto interfacial y `σ = ±1`, simplex y métrica simplecial (`detG_simplecial`, forma cuadrática positiva), potencial de Landau y bifurcación térmica, ley crítica de masa, disipación cosmológica (Teo. 5.7), banco finito, residuo de cierre, volumen gris e **índice 1D** (`indice_no_nulo_iff_cambio`) |
| **Computación clónica** | `Clonic` | masas enteras exactas, selector binario (`selector_count`), ronda darwiniana e iterada (`massW_darwinIter_G`), hermanos y contracción exacta, LOGOS con alternancia arbitraria de cuantificadores (`runQ_all`), negabinario (`wval`, `wval_inj`, `wval_eq_pn`) |

Cada módulo cita en su cabecera la fuente exacta (documento, teorema) y el ítem del plan
(`P1.8`, `P4.3`, `P14.4`, …). Estado ítem por ítem: [`docs/ESTADO.md`](docs/ESTADO.md).

### Glosario mínimo

- **Ecuación SAT**: la máscara `S(F)` como entero cuyo bit `pos(a)` dice si `a` falsifica `F`.
- **DSOP**: unión disjunta de subcubos (Disjoint Sum Of Products); `χ⊔` es su tamaño mínimo.
- **COVERTRACE**: el compilador que convierte una CNF en la DSOP exacta de su región prohibida.
- **HESS**: la linealización de una CNF como problema MAX-LIN2 con umbral `B` exacto.
- **Cook–Levin**: `SAT` es NP-completo.
- **GET / geometrías epistémicas**: la geometría del espacio de etiquetas (ancho medio, curvatura); es la parte bloqueada por Mathlib.

## Qué falta

Nada de esto se reclama como probado; el detalle está en [`docs/ESTADO.md`](docs/ESTADO.md).

1. **Cook–Levin (`SAT` es NP-completo)** — la única pieza grande a medias. Cerrado:
   etapas 1–4b-4, es decir, el paso local de la máquina, la configuración como bits, la CNF
   de forma de fila, circuitos y Tseitin, el mux unario, el despacho y 28 ramas `doOp`.
   Faltan: las **ramas de control** (`br`, `enter`, `enterB`, `loopStep`), el **constructor
   de CNF** con cota polinómica, la **corrección global** (con `WF` preservada) y el
   **ensamblaje** `NPHard satLang` / `InNPComplete satLang`. Con ella caen también las
   clasificaciones de dureza (`R ⊆ U(F)` es coNP-completo).
2. **Elevación prima** (`P5.1`–`P5.8`): `N⁺_F`, `N⁻_F`, perfil de violaciones,
   `ω(N⁻_F) = log₂ τ(N⁻_F)`, leyes `log₂`. Requiere construir aritmética prima en el núcleo.
3. **Simetría, rango y compresión** (`P10.1`–`P10.5`: Burnside firmado, bloques
   tensoriales, `HAMPATH`), **cotas espectrales** (`P8.2`–`P8.4`), **ZDD** (`P4.1(b)`) y
   **composición por regiones** (`P4.4`).
4. **Geometrías epistémicas** (`GET` y `F12`): bloqueadas por Mathlib — geometría convexa,
   medida e integrales, `π`, probabilidad, EDO.
5. **Manuscritos restantes** (`F13`): *Conocimiento finito es SAT*, *Normalización
   certificada* (`P = NP` condicional), Lema 6.1 de Zhang y ECDLP.
6. **Capa analítica de Física riveriana**: Lema 3.5 (BPS), Lema 4.2 (modos cero), solitón y
   fórmula de índice están en `analitico/` (con Mathlib); siguen fuera el operador de
   Fredholm sobre `H¹(ℝ) → L²(ℝ)`, la no normalizabilidad de `ψ₋`, el apéndice D, `D_KL` y
   el Teo. 5.15.

## Estructura

```
.
├── Riveros.lean          raíz: importa los 40 módulos
├── Riveros/              40 módulos (22 669 líneas, 1 250 teoremas, 373 definiciones)
├── verify/               check_axioms.lean (1 352 #print axioms) + barridos de CubeDiff
├── analitico/            capa analítica de Física riveriana (requiere Mathlib)
├── figures/              mapa de la obra (TikZ + PDF + PNG, es/en)
├── docs/ESTADO.md        estado ítem por ítem: qué hay y qué falta
├── LICENSE.txt           licencia propietaria (Oscar Riveros, 2026)
├── lakefile.toml         paquete `riveros`, lib `Riveros` (roots = ["Riveros"])
└── lean-toolchain        leanprover/lean4:v4.37.1
```

Hay un workflow de CI en `.github/workflows/build.yml` que en cada push repite la
verificación (`lake build` + auditoría de axiomas + barrido de `CubeDiff`) y falla si
aparece `sorryAx`, un axioma fuera de los tres estándar o un par con fallos. Ejecutado el
2026-12-29 en GitHub Actions: **verde** (`lean` en 1 m 38 s), con
`declaraciones auditadas: 1352`, `lineas con axiomas distintos de los tres estandar: 0` y
`Build completed successfully (85 jobs)`.

## De dónde nace

Esta biblioteca es la *formalización*; el corpus original —manuscritos, PDFs, fuentes
LaTeX, figuras y el código de verificación empírica— vive en:

**<https://github.com/maxtuno/riveros_obras_completas>**

La figura de portada es el mapa de ese corpus: un objeto central `U(F)` (la región
prohibida), cinco lenguajes de representación, dos elevaciones, un puente y dos ramas
(Física riveriana y Computación clónica). Cada teorema de aquí es la versión formal de un
resultado de allí; el plan de formalización traduce cada resultado a un ítem `Pk.j` con su
fuente exacta ([`docs/ESTADO.md`](docs/ESTADO.md)).

## Estatuto

El marco usa cuatro etiquetas; en esta biblioteca aparecen las tres primeras:

- **[DEMOSTRADO]** — todo teorema de `Riveros/`: prueba completa verificada por el núcleo de
  Lean 4 (`#print axioms` sólo muestra `propext`, `Classical.choice`, `Quot.sound`).
- **[MODELO]** — las clases `P`, `NP`, `coNP` y las reducciones se enuncian sobre el modelo
  de máquina de `Riveros/Complexity.lean`; los enunciados de *Física riveriana* y
  *Computación clónica* son traducciones al lenguaje discreto (`ℚ`, `List`, `Nat`) de los
  del tratado, no los enunciados analíticos.
- **[PENDIENTE]** — lo que falta está listado arriba y en `docs/ESTADO.md`; nada se declara
  probado sin estarlo.
- **[METAFORMAL]** — las decisiones de formalización están documentadas en
  `docs/ESTADO.md` (§ *Notas metafórmales*).

## Cómo citar

```
Riveros: formalización en Lean 4 de las Obras de Oscar Riveros (2026)
https://github.com/maxtuno/Riveros
```

## Licencia

Propietaria, todos los derechos reservados. Texto completo en [`LICENSE.txt`](LICENSE.txt):

> Copyright (c) 2026 Oscar Riveros.
> All rights reserved.
>
> This source code and associated materials are proprietary.
> Unauthorized use, distribution, or modification is prohibited
> without explicit written permission from the copyright holder.

El repositorio es privado por coherencia con esa licencia: el acceso no implica permiso de
uso. Las obras de las que esta biblioteca nace
([`maxtuno/riveros_obras_completas`](https://github.com/maxtuno/riveros_obras_completas))
llevan el mismo texto de licencia (su `LICENSE.txt` es idéntico: `Copyright (c) 2026 Oscar
Riveros`, todos los derechos reservados).

Repositorio privado. Autor: Oscar Riveros.
