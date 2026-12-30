# Riveros

<a id="es"></a>**Español** · [English](#en)

## **Formalización del corpus de obra de Oscar Riveros.**

Biblioteca de matemática formal verificada por el núcleo de Lean 4.

![Mapa de la obra](figures/mapa-es.png)

| métrica | valor |
|---|---|
| módulos | 51 |
| líneas de Lean | 28 702 |
| teoremas y lemas | 1 470 |
| definiciones | 420 |
| declaraciones auditadas con `#print axioms` | 1 649 (1 587 en `verify/check_axioms.lean` + 62 de las dos analíticas) |
| axiomas que aparecen | `propext`, `Classical.choice`, `Quot.sound` (los tres estándar de Lean) |
| toolchain | `leanprover/lean4:v4.37.1` |
| versión | `v0.2.0` |
| dependencias | Mathlib `v4.37.1`: **todo** el paquete, una sola lib `Riveros` |
| licencia | propietaria, todos los derechos reservados ([`LICENSE.txt`](LICENSE.txt)) |

---

## Uso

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

La primera vez, con red: `lake exe cache get` (oleans de Mathlib) y `lake build`.

```bash
lake build                                        # 51 módulos + raíz → 5 941 jobs, exit 0
lake env lean verify/check_axioms.lean            # 1 587 #print axioms, exit 0
lake env lean verify/check_axioms_analitico.lean  # 34 #print axioms, exit 0
lake env lean verify/check_axioms_indice.lean     # 28 #print axioms, exit 0
lake env lean verify/verify_cubediff.lean         # barrido exhaustivo de CubeDiff, exit 0
```

- `check_axioms.lean` imprime una línea por declaración. Éxito = exit 0 y **ninguna** línea
  con `sorryAx`; los únicos axiomas que pueden aparecer son `propext`,
  `Classical.choice` y `Quot.sound` (1 253 declaraciones dependen de alguno; 99 de ninguno).
- `verify_cubediff.lean` comprueba con `#eval` la cobertura y la disjunción de `cubeDiff`
  para **todos** los pares de patrones con `n = 1..4` (9, 81, 729, 6 561 pares) y la cota de
  tamaño de la diferencia. Éxito = exit 0 y ningún par con fallos distintos de 0.
- Higiene (comprobada quitando comentarios): 0 `sorry`, `admit`, `native_decide`, `unsafe`,
  `partial`, `axiom`, `implemented_by`, `extern`, `set_option`, `#eval` en los 51 módulos.
- `lake build` emite 197 avisos de estilo (deprecaciones `if_pos`/`if_neg` y argumentos
  `simp` sin usar, todos en módulos tempranos): deuda de estilo, no toca enunciados ni
  axiomas.
- La capa analítica de Física riveriana (`Riveros/FisicaAnalitica.lean`,
  `Riveros/IndiceFredholm.lean`) es parte de la misma lib `Riveros` (no hay lib aparte):
  sus auditorías, `verify/check_axioms_analitico.lean` (34 `#print axioms`) y
  `verify/check_axioms_indice.lean` (28), salen con los mismos tres axiomas y sin
  `sorryAx`.

## Qué hay

| grupo | módulos | contenido |
|---|---|---|
| **Ecuación SAT** | `SATEquation`, `ClauseMask`, `Parity`, `CubeVolume`, `Cubes`, `MaskAlgebra` | `mask` (el entero de la Ecuación SAT), `mask_testBit` (unicidad), `#SAT = 2ⁿ − popcnt S(F)`, forma cerrada de la máscara de cláusula, Thue–Morse, cota inferior DSOP de la paridad |
| **Subcubos y DSOP** | `CubeDiff`, `AddCube`, `CubeInter`, `Witness`, `Dsop`, `Contain`, `Query`, `Dfcnf` | `cubeDiff`/`addCube` (Teo. 4.1), testigo voraz y su coste (Prop. 4.2), COVERTRACE es una DSOP exacta (Teo. 7.3), dualidad DSOP ⇔ DF-CNF (Teo. 4.3), verificador de DSOP |
| **Fourier y HESS** | `Walsh`, `Hess`, `FourierSparsity`, `Affine`, `AffineGen` | transformada de Walsh–Hadamard y Parseval sobre `Int`, identidad de Fourier de una cláusula, espectro exacto de un cubo (`2^{k(p)}`), Teo. 3.4 para sistemas lineales arbitrarios |
| **Complejidad** | `Complexity`, `Encoding`, `SatVerifier`, `ComplexityClosure`, `ComplexityInter` | máquina de pila de coste unitario (`St`, `Op`, `Prog`, `run`, `cost`), clases P/NP/coNP y reducciones, `CNF ↔ Word`, **`SAT ∈ NP`** (`verLang_inNP`), cierre de P por ∩, ∪ y complemento bajo la disciplina `noSwap` |
| **Cook–Levin** (en curso) | `Machine`, `CompileMachine`, `Config`, `Tableau`, `Circuit`, `Builder`, `Trans`, `Mux`, `Dispatch`, `Branch`, `BranchMux`, `BranchTape`, `BranchControl`, `BranchControl2`, `BranchControl3`, `Wf`, `ClauseShift`, `StepCnf`, `StepAssemble`, `StepBranch`, `StepGrid` | etapas 1–4b-6: control explícito y paso local (`flat_exec`), configuración como vector de bits, `rowOK_iff`, circuitos y Tseitin (`tseitin_sat_iff`), mux unario (`muxGates_val`), despacho (`dispatch_row`), **28 de las ramas `doOp`** y **las cuatro ramas de control** (`br` con sus seis condensados, `enter`, `enterB`, `loopStep`) con su teorema de corrección (`asgGates_spec`, `branch_generic`, `branch_at`, `branch_zones`, `readGates_val`, `branch_br_core`, `branch_enter0`, `branch_enter`, `branch_enterB`, `branch_loopStep`) |
| **Física riveriana** | `FisicaSelector`, `FisicaFases`, `FisicaCierre`, `FisicaAnalitica`, `IndiceFredholm` | salto interfacial y `σ = ±1`, simplex y métrica simplecial (`detG_simplecial`, forma cuadrática positiva), potencial de Landau y bifurcación térmica, ley crítica de masa, disipación cosmológica (Teo. 5.7), banco finito, residuo de cierre, volumen gris e **índice 1D** (`indice_no_nulo_iff_cambio`); y en `ℝ` (Mathlib): Lema 3.5 (BPS, `bps_factorizacion`), modos cero (`psiPlus_zero`), solitón (`psiSoliton_zero`, `bogomolny_tanh`), softmax, Lema C.1 y Teorema C.2 (`kerQ_unico`, `indice_formula_C2`, `cuadradoIntegrable_psiSoliton`, `teorema_C2_soliton`) |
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

## Qué falta aún / en progreso

El detalle está en [`docs/ESTADO.md`](docs/ESTADO.md).

1. **Cook–Levin (`SAT` es NP-completo)** — la única pieza grande a medias. Cerrado:
   etapas 1–4b-6, es decir, el paso local de la máquina, la configuración como bits, la CNF
   de forma de fila, circuitos y Tseitin, el mux unario, el despacho, 28 ramas `doOp`, la rama `br` con sus seis condensados de un bit, `enter` (salto y apilado), `enterB` (contador leído de la fila) y `loopStep` (bucle).
   Cerrado además el **constructor de CNF** del tableau (`tableauCnf`, `tableau_rows`), el
   **área de ramas** y el **circuito de paso completo** (`stepCircuit_spec`: salida en las
   últimas `cfgLen` variables) con su cota de tamaño (`stepCircuit_length_le`).
   Cerrada la rejilla del tableau con paso `|gs|` (`StepGrid`: `tableauCnfP`,
   `tableau_rowsP`), el **paso de fila** (`row_step`: la fila `j+1` es
   `encCfg (stepPure code (decCfg x_j))`), la **traza** (`tableauP_trace`) y la dirección
   «la CNF satisfacible ⇒ la máquina acepta» (`tableauP_accepts`).
   Faltan: la recíproca (construir el testigo a partir de la traza), el empaquetado
   `IsPolyComputable` de la cota de tamaño y el **ensamblaje** `NPHard satLang` /
   `InNPComplete satLang`. Con ella caen también las clasificaciones de dureza
   (`R ⊆ U(F)` es coNP-completo).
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
   fórmula de índice están en `Riveros/FisicaAnalitica.lean` y `Riveros/IndiceFredholm.lean`
   (con Mathlib, dentro de la lib `Riveros`); siguen fuera el operador de
   Fredholm sobre `H¹(ℝ) → L²(ℝ)`, la no normalizabilidad de `ψ₋`, el apéndice D, `D_KL` y
   el Teo. 5.15.

## Estructura

```
.
├── Riveros.lean          raíz: importa los 46 módulos
├── Riveros/              46 módulos (26 163 líneas, 1 386 teoremas, 390 definiciones)
├── verify/               3 auditorías de axiomas (1 535 #print axioms) + barridos de CubeDiff
├── figures/              mapa de la obra (TikZ + PDF + PNG, es/en)
├── docs/ESTADO.md        estado ítem por ítem: qué hay y qué falta
├── LICENSE.txt           licencia propietaria (Oscar Riveros, 2026)
├── lakefile.toml         paquete `riveros`, una lib `Riveros` (roots = ["Riveros"]), requiere Mathlib
└── lean-toolchain        leanprover/lean4:v4.37.1
```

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

## Licencia

Texto completo en [`LICENSE.txt`](LICENSE.txt):

> Copyright (c) 2026 Oscar Riveros.
> All rights reserved.
>
> This source code and associated materials are proprietary.
> Unauthorized use, distribution, or modification is prohibited
> without explicit written permission from the copyright holder.

Autor: Oscar Riveros.

---
---

<a id="en"></a>[Español](#es) · **English**

## **Formalization of Oscar Riveros's collected works.**

Formal mathematics library verified by the Lean 4 kernel.

![Map of the work](figures/mapa-en.png)

| metric | value |
|---|---|
| modules | 51 |
| lines of Lean | 28 702 |
| theorems and lemmas | 1 470 |
| definitions | 420 |
| declarations audited with `#print axioms` | 1 649 (1 587 in `verify/check_axioms.lean` + 62 from the two analytic audits) |
| axioms that appear | `propext`, `Classical.choice`, `Quot.sound` (the three standard Lean axioms) |
| toolchain | `leanprover/lean4:v4.37.1` |
| version | `v0.2.0` |
| dependencies | Mathlib `v4.37.1`: the **whole** package, a single lib `Riveros` |
| license | proprietary, all rights reserved ([`LICENSE.txt`](LICENSE.txt)) |

---

## Usage

```bash
# 1) local copy (recommended if Lake has no configured credentials)
git clone https://github.com/maxtuno/Riveros.git ../Riveros
```

```toml
# 2) consumer's lakefile.toml, pointing at that copy
[[require]]
name = "riveros"
path = "../Riveros"
```

If Lake has credentials, `git = "https://github.com/maxtuno/Riveros.git"` works instead of
`path`.

```lean
import Riveros

#check @Riveros.SAT.mask_testBit   -- (mask n p).testBit (pos a) = p a
#check @Riveros.SAT.cov_trace      -- Cov(trace F) = U(F)
#check @Riveros.Cx.verLang_inNP    -- SAT ∈ NP
#check @Riveros.Cx.rowOK_iff       -- a valid tableau row is exactly encCfg
#check @Riveros.Fisica.detG_simplecial
#check @Riveros.Clonic.wval_inj
```

The consumer needs the same toolchain (`leanprover/lean4:v4.37.1`, pinned in
`lean-toolchain`): `elan toolchain install leanprover/lean4:v4.37.1`.

## Reproducible verification

First time, with network: `lake exe cache get` (Mathlib oleans) and `lake build`.

```bash
lake build                                        # 51 modules + root → 5 941 jobs, exit 0
lake env lean verify/check_axioms.lean            # 1 587 #print axioms, exit 0
lake env lean verify/check_axioms_analitico.lean  # 34 #print axioms, exit 0
lake env lean verify/check_axioms_indice.lean     # 28 #print axioms, exit 0
lake env lean verify/verify_cubediff.lean         # exhaustive CubeDiff sweep, exit 0
```

- `check_axioms.lean` prints one line per declaration. Success = exit 0 and **no** line
  containing `sorryAx`; the only axioms that can appear are `propext`, `Classical.choice`
  and `Quot.sound` (1 253 declarations depend on some of them; 99 on none).
- `verify_cubediff.lean` checks with `#eval` the coverage and disjointness of `cubeDiff`
  for **all** pairs of patterns with `n = 1..4` (9, 81, 729, 6 561 pairs) and the size bound
  on the difference. Success = exit 0 and no pair with a non-zero failure count.
- Hygiene (checked with comments stripped): 0 `sorry`, `admit`, `native_decide`, `unsafe`,
  `partial`, `axiom`, `implemented_by`, `extern`, `set_option`, `#eval` in the 51 modules.
- `lake build` emits 197 style warnings (deprecated `if_pos`/`if_neg` and unused `simp`
  arguments, all in early modules): style debt, it touches neither statements nor axioms.
- The analytic layer of Riverian Physics (`Riveros/FisicaAnalitica.lean`,
  `Riveros/IndiceFredholm.lean`) is part of the same `Riveros` lib (there is no separate
  lib): its audits, `verify/check_axioms_analitico.lean` (34 `#print axioms`) and
  `verify/check_axioms_indice.lean` (28), come out with the same three axioms and no
  `sorryAx`.

## What's in it

| group | modules | contents |
|---|---|---|
| **SAT Equation** | `SATEquation`, `ClauseMask`, `Parity`, `CubeVolume`, `Cubes`, `MaskAlgebra` | `mask` (the SAT Equation integer), `mask_testBit` (uniqueness), `#SAT = 2ⁿ − popcnt S(F)`, closed form of the clause mask, Thue–Morse, DSOP lower bound for parity |
| **Subcubes and DSOP** | `CubeDiff`, `AddCube`, `CubeInter`, `Witness`, `Dsop`, `Contain`, `Query`, `Dfcnf` | `cubeDiff`/`addCube` (Thm 4.1), greedy witness and its cost (Prop. 4.2), COVERTRACE is an exact DSOP (Thm 7.3), DSOP ⇔ DF-CNF duality (Thm 4.3), DSOP verifier |
| **Fourier and HESS** | `Walsh`, `Hess`, `FourierSparsity`, `Affine`, `AffineGen` | Walsh–Hadamard transform and Parseval over `Int`, Fourier identity of a clause, exact spectrum of a cube (`2^{k(p)}`), Thm 3.4 for arbitrary linear systems |
| **Complexity** | `Complexity`, `Encoding`, `SatVerifier`, `ComplexityClosure`, `ComplexityInter` | unit-cost stack machine (`St`, `Op`, `Prog`, `run`, `cost`), classes P/NP/coNP and reductions, `CNF ↔ Word`, **`SAT ∈ NP`** (`verLang_inNP`), closure of P under ∩, ∪ and complement under the `noSwap` discipline |
| **Cook–Levin** (in progress) | `Machine`, `CompileMachine`, `Config`, `Tableau`, `Circuit`, `Builder`, `Trans`, `Mux`, `Dispatch`, `Branch`, `BranchMux`, `BranchTape`, `BranchControl`, `BranchControl2`, `BranchControl3`, `Wf`, `ClauseShift`, `StepCnf`, `StepAssemble`, `StepBranch`, `StepGrid` | stages 1–4b-6: explicit control and local step (`flat_exec`), configuration as a bit vector, `rowOK_iff`, circuits and Tseitin (`tseitin_sat_iff`), unary mux (`muxGates_val`), dispatch (`dispatch_row`), **28 of the `doOp` branches** and **the four control branches** (`br` with its six condensates, `enter`, `enterB`, `loopStep`) with their correctness theorem (`asgGates_spec`, `branch_generic`, `branch_at`, `branch_zones`, `readGates_val`, `branch_br_core`, `branch_enter0`, `branch_enter`, `branch_enterB`, `branch_loopStep`) |
| **Riverian Physics** | `FisicaSelector`, `FisicaFases`, `FisicaCierre`, `FisicaAnalitica`, `IndiceFredholm` | interface jump and `σ = ±1`, simplex and simplicial metric (`detG_simplecial`, positive quadratic form), Landau potential and thermal bifurcation, critical mass law, cosmological dissipation (Thm 5.7), finite bank, closure residue, grey volume and the **1D index** (`indice_no_nulo_iff_cambio`); and over `ℝ` (Mathlib): Lemma 3.5 (BPS, `bps_factorizacion`), zero modes (`psiPlus_zero`), soliton (`psiSoliton_zero`, `bogomolny_tanh`), softmax, Lemma C.1 and Theorem C.2 (`kerQ_unico`, `indice_formula_C2`, `cuadradoIntegrable_psiSoliton`, `teorema_C2_soliton`) |
| **Clonic Computing** | `Clonic` | exact integer masses, binary selector (`selector_count`), Darwinian round and its iterate (`massW_darwinIter_G`), siblings and exact contraction, LOGOS with arbitrary quantifier alternation (`runQ_all`), negabinary (`wval`, `wval_inj`, `wval_eq_pn`) |

Each module cites in its header the exact source (document, theorem) and the plan item
(`P1.8`, `P4.3`, `P14.4`, …). Item-by-item status: [`docs/ESTADO.md`](docs/ESTADO.md).

### Minimal glossary

- **SAT Equation**: the mask `S(F)` as an integer whose bit `pos(a)` says whether `a` falsifies `F`.
- **DSOP**: disjoint union of subcubes (Disjoint Sum Of Products); `χ⊔` is its minimum size.
- **COVERTRACE**: the compiler that turns a CNF into the exact DSOP of its forbidden region.
- **HESS**: the linearization of a CNF as a MAX-LIN2 problem with exact threshold `B`.
- **Cook–Levin**: `SAT` is NP-complete.
- **GET / epistemic geometries**: the geometry of the label space (mean width, curvature); it is the part blocked by Mathlib.

## What's still missing / in progress

Details are in [`docs/ESTADO.md`](docs/ESTADO.md).

1. **Cook–Levin (`SAT` is NP-complete)** — the only large piece half done. Closed:
   stages 1–4b-6, that is, the machine's local step, the configuration as bits, the row-form
   CNF, circuits and Tseitin, the unary mux, dispatch, 28 `doOp` branches, the `br` branch with its
   six one-bit condensates, `enter` (jump and push), `enterB` (counter from the row) and `loopStep` (loop).
   Closed as well: the tableau's **CNF constructor** (`tableauCnf`, `tableau_rows`), the
   **branch area** and the **full step circuit** (`stepCircuit_spec`: output in the last
   `cfgLen` variables) with its size bound (`stepCircuit_length_le`).
   Closed also the tableau grid with pitch `|gs|` (`StepGrid`: `tableauCnfP`,
   `tableau_rowsP`), the **row step** (`row_step`: row `j+1` is
   `encCfg (stepPure code (decCfg x_j))`), the **trace** (`tableauP_trace`) and the
   direction “the CNF is satisfiable ⇒ the machine accepts” (`tableauP_accepts`).
   Missing: the converse (building the witness from the trace), the `IsPolyComputable`
   packaging of the size bound, and the **assembly** `NPHard satLang` /
   `InNPComplete satLang`. The hardness classifications fall with it
   (`R ⊆ U(F)` is coNP-complete).
2. **Prime elevation** (`P5.1`–`P5.8`): `N⁺_F`, `N⁻_F`, violation profile,
   `ω(N⁻_F) = log₂ τ(N⁻_F)`, `log₂` laws. Requires building prime arithmetic in the core.
3. **Symmetry, rank and compression** (`P10.1`–`P10.5`: signed Burnside, tensor
   blocks, `HAMPATH`), **spectral bounds** (`P8.2`–`P8.4`), **ZDD** (`P4.1(b)`) and
   **composition by regions** (`P4.4`).
4. **Epistemic geometries** (`GET` and `F12`): blocked by Mathlib — convex geometry,
   measure and integrals, `π`, probability, ODEs.
5. **Remaining manuscripts** (`F13`): *Finite knowledge is SAT*, *Certified
   normalization* (conditional `P = NP`), Zhang's Lemma 6.1 and ECDLP.
6. **Analytic layer of Riverian Physics**: Lemma 3.5 (BPS), Lemma 4.2 (zero modes), soliton
   and index formula are in `Riveros/FisicaAnalitica.lean` and `Riveros/IndiceFredholm.lean`
   (with Mathlib, inside the `Riveros` lib); still outside: the Fredholm
   operator on `H¹(ℝ) → L²(ℝ)`, the non-normalizability of `ψ₋`, Appendix D, `D_KL` and
   Thm 5.15.

## Layout

```
.
├── Riveros.lean          root: imports the 51 modules
├── Riveros/              51 modules (28 702 lines, 1 470 theorems, 420 definitions)
├── verify/               3 axiom audits (1 649 #print axioms) + CubeDiff sweeps
├── figures/              map of the work (TikZ + PDF + PNG, es/en)
├── docs/ESTADO.md        item-by-item status: what's in, what's missing
├── LICENSE.txt           proprietary license (Oscar Riveros, 2026)
├── lakefile.toml         package `riveros`, one lib `Riveros` (roots = ["Riveros"]), requires Mathlib
└── lean-toolchain        leanprover/lean4:v4.37.1
```

## Where it comes from

This library is the *formalization*; the original corpus —manuscripts, PDFs, LaTeX
sources, figures and the empirical verification code— lives at:

**<https://github.com/maxtuno/riveros_obras_completas>**

The cover figure is the map of that corpus: one central object `U(F)` (the forbidden
region), five representation languages, two liftings, one bridge and two branches (Riverian
Physics and Clonic Computing). Every theorem here is the formal version of a result there;
the formalization plan translates each result into an item `Pk.j` with its exact source
([`docs/ESTADO.md`](docs/ESTADO.md)).

## Status

The framework uses four labels; this library uses the first three:

- **[DEMOSTRADO]** (proved) — every theorem in `Riveros/`: complete proof verified by the
  Lean 4 kernel (`#print axioms` only shows `propext`, `Classical.choice`, `Quot.sound`).
- **[MODELO]** (model) — the classes `P`, `NP`, `coNP` and the reductions are stated over
  the machine model of `Riveros/Complexity.lean`; the statements of *Riverian Physics* and
  *Clonic Computing* are translations into discrete language (`ℚ`, `List`, `Nat`) of those
  of the treatise, not the analytic statements.
- **[PENDIENTE]** (pending) — what is missing is listed above and in `docs/ESTADO.md`;
  nothing is claimed proved without being so.
- **[METAFORMAL]** (metaformal) — the formalization decisions are documented in
  `docs/ESTADO.md` (§ *Notas metafórmales*).

## License

Full text in [`LICENSE.txt`](LICENSE.txt):

> Copyright (c) 2026 Oscar Riveros.
> All rights reserved.
>
> This source code and associated materials are proprietary.
> Unauthorized use, distribution, or modification is prohibited
> without explicit written permission from the copyright holder.

Author: Oscar Riveros.
