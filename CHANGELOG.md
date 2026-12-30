# Changelog

Formato: [Keep a Changelog](https://keepachangelog.com/es-ES/1.1.0/); versionado semántico.
Cada versión corresponde a un estado verificado con `lake build`, las tres auditorías de
axiomas y `verify/verify_cubediff.lean`.

## [0.2.0] - 2026-12-30

Cierre de la etapa **4b-5** (constructor de CNF del tableau y circuito de paso) y de la
dirección principal de **4b-6** (corrección global) de P14.4 (*SAT es NP-completo*).

### Añadido

- `Riveros/ClauseShift.lean`: cota de literales de `formClauses` (`formClauses_litsLt`),
  CNF desplazada por fila (`shiftCnf`, `cnfSat_shiftCnf`, `cnfSatAt_eq_cnfSat_readBits`),
  `cnfSat_rowsCnf`, `wordClauses`, `rowOK_of_wordClauses`.
- `Riveros/StepCnf.lean`: cota de literales del Tseitin, `tseitinGates_force`,
  `agree_of_gateEqs`, **`rows_glue`** (pegado de la fila `j+1` con las puertas sobre la
  fila `j`), `acceptClauses`/`accept_row_pc`, `tableauCnf` y **`tableau_rows`**.
- `Riveros/StepAssemble.lean`: `chain_blocks`, `dispLayers`/`dispLayers_spec` (cadena de
  despachos por el contador), `gatherBlock_spec` y **`step_gates_of_branches`**.
- `Riveros/StepBranch.lean`: catálogo de los bloques de las 38 formas de `Instr`
  (`branchBlk`/`branchOver`), **`branchBlk_spec`** (pegado de los 38 teoremas de rama),
  `chain_blocks_base`, **`branchArea_spec`**, **`stepCircuit`/`stepCircuit_spec`** (el
  circuito de paso completo; salida en las últimas `cfgLen` variables),
  `stepCircuit_wf` y **`stepCircuit_length_le`** (cota polinómica del tamaño).
- `Riveros/StepGrid.lean`: rejilla del tableau con **paso `|gs|`** (`rowAtP`, `rowsCnfP`,
  `acceptClausesP`, `rows_glueP`, `tableauCnfP`, **`tableau_rowsP`**), **`row_step`**,
  **`tableauP_trace`** y **`tableauP_accepts`** (CNF satisfacible + sala ⇒ la máquina
  acepta en `T` pasos).
- `CHANGELOG.md` y etiqueta `v0.2.0`.

### Corregido

- `StepAssemble.lean`: la cota `hf` de `dispLayers_spec` y `step_gates_of_branches`
  comparaba con `gs0.length` en vez de `x.length + gs0.length` (el índice de `f` es
  absoluto); con ella ninguna instanciación del área de ramas la satisfacía.
- **Defecto de diseño de `tableauCnf`** (ronda 49): el paso de filas era `cfgLen`, que no
  deja sitio al bloque de puertas internas del circuito de paso (mide `|stepCircuit| ≫
  cfgLen`). La rejilla correcta usa paso `|gs|`; con ella la recogida de la etapa `j` *es*
  la fila `j+1`. La versión con paso `cfgLen` se conserva por compatibilidad, pero la que
  se usa en la corrección global es `tableauCnfP`.

### Cifras

- 51 módulos, 28 702 líneas, 1 470 teoremas, 420 definiciones, 100 `example`.
- `lake build` → 5 941 jobs, exit 0. `verify/check_axioms.lean` → 1 587 `#print axioms`,
  0 `sorryAx`, sólo `propext`, `Classical.choice`, `Quot.sound`.
- Auditorías analíticas: 34 + 28. Total auditado: 1 649.

## [0.1.0] - 2026-12-29

Primera versión publicada: 46 módulos, 26 163 líneas, 1 432 teoremas. Corpus de la obra
de Oscar Riveros en Lean 4: Ecuación SAT y subcubos/DSOP, Fourier y HESS, complejidad
(`SAT ∈ NP`), Cook–Levin hasta la etapa 4b-4 (las 38 ramas del paso local), Física
riveriana (capa discreta y capa analítica en Mathlib) y Computación clónica.
