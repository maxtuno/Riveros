# Estado de la formalización

Documento vivo. Última actualización: **2026-12-29**.

Leyenda: `LISTO` (compila sin `sorry`, sin axiomas añadidos) · `EN CURSO` ·
`PENDIENTE` · `BLOQUEADO` (requiere Mathlib o un desarrollo previo grande) ·
`RETIRADO` (fuera del alcance de formalización por decisión del investigador).

Cifras verificadas el 2026-12-29 (medidas sobre esta misma copia):

- **40 módulos**, **22 669 líneas**, **1 250 teoremas y lemas**, **373 definiciones**,
  73 `example`.
- `lake build` → exit 0, **85 jobs**, **25 s** desde cero (sin `.lake`), con 197 avisos de
  estilo (deprecaciones `if_pos`/`if_neg` y argumentos `simp` sin usar, todos en módulos
  tempranos; ninguno toca enunciados ni axiomas).
- `verify/check_axioms.lean` → exit 0, **1 352** `#print axioms` = los 1 250 teoremas y
  lemas (comprobado: 0 sin auditar → `Riveros/*.lean` cruce de nombres) más 102
  definiciones/estructuras. De ellas, 1 253 dependen de algún axioma y 99 de ninguno;
  axiomas usados: `propext` (1 248), `Classical.choice` (960), `Quot.sound` (913);
  **0 `sorryAx`**.
- Higiene (código sin comentarios): 0 `sorry` / `admit` / `native_decide` / `unsafe` /
  `partial` / `axiom` / `implemented_by` / `@[extern` / `set_option` / `#eval` en los 40
  módulos.
- `verify/verify_cubediff.lean` → exit 0; cobertura y disjunción de `cubeDiff` para todos
  los pares de patrones con `n = 1..4` (9, 81, 729, 6561 pares), 0 fallos.
- CI: `.github/workflows/build.yml` (build + auditoría + barrido). **Ejecutado el
  2026-12-29 en GitHub Actions y en verde** (job `lean`, 1 m 38 s): `Build completed
  successfully (85 jobs)`, `declaraciones auditadas: 1352`, `lineas con axiomas distintos
  de los tres estandar: 0`, sin fallos en el barrido de `CubeDiff`.
- Repositorio: `maxtuno/Riveros`, **PRIVATE** (comprobado por API el 2026-12-29). El
  contenido anterior del remoto (un informe de mercado del arte: 7 PNG + un README) fue
  reemplazado por esta biblioteca en el push de `0d7ffde`; se conservó una copia local del
  contenido anterior fuera de este repositorio.
- Licencia: propietaria, todos los derechos reservados (`LICENSE.txt`, idéntica al
  `LICENSE.txt` de `riveros_obras_completas`).

---

## Lo que hay, por área

### F1 — Núcleo SAT (`SATEquation`, `ClauseMask`, `CubeVolume`, `MaskAlgebra`)

`P1.1`–`P1.11` **LISTO**. La posición binaria inyecta asignaciones en `[0, 2ⁿ)`
(`pos`, `pos_lt`, `pos_inj`); la máscara `mask` y su forma de bit **`mask_testBit`**;
unicidad (`mask_inj`); `#SAT = 2ⁿ − popcnt S(F)`; forma cerrada de la máscara de cláusula
(`clauseMask_eq_mask`); la suma de la CNF es el OR de las máscaras (`mask_falsifies`);
dualidad acarreo–disyunción (`powSum_eq_orPow_iff`); volumen `|Q(p)| = 2^{#libres}`.

### F2 — Paridad y Thue–Morse (`Parity`, `Cubes`, `MaskAlgebra`)

`P2.1`–`P2.5` **LISTO**. `S(F_n)` es el número de Thue–Morse (`testBit_parityMask`); ningún
subcubo con coordenada libre es monocromático para la paridad (`cube_not_monochromatic`);
cota inferior DSOP `χ⊔(O_n) ≥ 2^{n−1}` y fragmentación de COVERTRACE
(`covertrace_parity_fragmentation`); recursión de la máscara (`parityMask_succ`).

### F3 — COVERTRACE-SAT (`CubeDiff`, `AddCube`, `CubeInter`, `Witness`, `Dsop`)

| id | ítem | estado |
|---|---|---|
| P3.1 | cubos, `vol`, `cubeDiff`, `addCube`, cota de tamaño | **LISTO** |
| P3.2 | invariante y correctitud (Teo. 4.1); `#SAT = 2ⁿ − volSum` | **LISTO** (`cov_trace`, `disjFam_trace`, `satCount_eq_sub_volSum`) |
| P3.3 | tiempo y espacio parametrizados; testigo voraz | **LISTO** (`witness_not_cov`, `witnessWork_le`, `trace_length_eq_workT`) |
| P3.4 | COVERTRACE compila `¬F` en DSOP exacta (Teo. 7.3, Prop. 7.2) | **LISTO** (`falsifies_eq_terms`, `trace_isDsop`) |
| P3.5 | codificación exacta del predicado SAT vía subcubos y certificado poliédrico | PENDIENTE |
| P3.6 | certificado de paridad / límite para CNF planas | PENDIENTE |
| P3.7 | colapso condicional de PH bajo compilador DSOP uniforme | PENDIENTE (condicional) |

### F4 — Complejidad de representaciones y consultas (`Walsh`, `Hess`, `FourierSparsity`, `Affine`, `AffineGen`, `Dfcnf`, `Contain`, `Query`)

| id | ítem | estado |
|---|---|---|
| P4.1 | inclusiones DSOP / ADSOP / ZDD / Fourier (Prop. 3.1) | **EN CURSO**: (a) afines **LISTO** (`cube_isAffineSet`, `adsopPieces_of_isDsop`), (c) Fourier **LISTO** (`fourierSparsity_le_of_disjFam`); falta (b) ZDD |
| P4.2 | cláusula ancha: `U(C)` es un cubo (Teo. 3.3) | **LISTO** (`clause_isDsop`, `chiDsop_clause_one`, `fourierSparsity_clauseInd`) |
| P4.3 | subespacio afín y Fourier (Teo. 3.4), sistemas arbitrarios | **LISTO** (`affine_teo34`, `affine_teo34_general`) |
| P4.4 | composición por regiones, puerta trasera heterogénea, treewidth de residuos | PENDIENTE |
| P4.5 | contención de un cubo y verificación de DSOP (Teo. 7.3, Cor. 7.4) | **LISTO** en la parte sin modelo (`containment_total_iff_unsat`, `verifyDsop_sound/complete`); la clasificación coNP es `P14.5` |
| P4.6 | consultas: bit, bloque, ecuación SAT, DSOP ⇔ DF-CNF, acarreo cero | **LISTO** (`bit_query`, `assignOf_block`, `chiDsop_iff_chiDfcnf`, `mask_eq_sum_of_cover`) |

### F5 — Elevación prima y aritmética modular

`P5.1`–`P5.8` **PENDIENTE** (`N⁺_F`, `N⁻_F`, perfil de violaciones,
`ω(N⁻_F) = log₂ τ(N⁻_F)`, identidades con `ω, τ, μ`, sombra modular, leyes `log₂`).
En el núcleo no hay `Nat.Prime` ni Bezout: hace falta construir antes la aritmética prima
(Bezout → lema de Euclides → unicidad de la factorización) o un sustituto abstracto.

### F8 — Walsh–Hadamard y cotas espectrales

| id | ítem | estado |
|---|---|---|
| P8.1 | transformada, ortogonalidad, inversión, Parseval (sobre `Int`) | **LISTO** (`walsh`, `orthogonality`, `walsh_inversion`, `parseval`) |
| P8.2 | cota espectral `χ⊔ ≥ 2^d max |f̂(α)|` | PENDIENTE |
| P8.3 | factorización de Walsh del vector de pesos y lectura espectral de Thue–Morse | PENDIENTE |
| P8.4 | DSOP como rango tensorial no negativo | PENDIENTE |

### F9 — HESS

| id | ítem | estado |
|---|---|---|
| P9.1 | identidad de Fourier de una cláusula y teorema global | **LISTO** (`subSum_parity`, `clause_identity`, `hess_identity`) |
| P9.2 | `score = 2^{K−1}·sat`, umbral exacto `B`, equivalencia de objetivos | **LISTO** (`hessU_eq_B_iff_models`, `eqCount_le_seven`) |
| P9.3, P9.4 | sonoridad/terminación del motor; estudio empírico de 624 instancias | **RETIRADO** (ingeniería y [VERIFICADO-COMPUTACIONAL], no teorema) |

### F10 — Simetría, rango y compresión

`P10.1`–`P10.5` **PENDIENTE**: acción firmada de `H_n`, Burnside firmado, bloques del
tensor, `HAMPATH ⇔ p(G) = 1`, dureza de SAT-ORBIT.

### F11 — GET (geometría epistémica tensorial)

| id | ítem | estado |
|---|---|---|
| P11.1 | match literal–tensor, tensores de copia, coherencia booleana | PENDIENTE (la parte finita es viable en el núcleo) |
| P11.2 | alfabeto efectivo, precio `q`-ario, transporte, planitud | PENDIENTE |
| P11.3 | ley del ancho medio `δ(S) = W(conv S)` | **BLOQUEADO** (geometría convexa, medida, integral ⇒ Mathlib) |
| P11.4 | fórmula exacta de la paridad y precios | **BLOQUEADO** (análisis real, `π`) |
| P11.5 | rigidez epistémica y curvatura de recursos | **BLOQUEADO** |

### F12 — Otras geometrías epistémicas

`P12.1`–`P12.9` **PENDIENTE**: Epistemic Geometry, Epistemic Geometry of Closure, Continuous
Epistemic Geometry, Coherent Flow, Epistemic Closure Nets, Physical Observer Geometry,
Locality / Soft Causal Cones, TCOC, Autorreferencia Segura. Varias exigen Mathlib
(probabilidad, operadores, EDO).

### F13 — Manuscritos restantes

| id | documento | estado |
|---|---|---|
| P13.1 | *Conocimiento finito es SAT* | PENDIENTE |
| P13.2 | *Normalización certificada* (Teo 1.1, límite de paridad, Teo 7.2: `P = NP` condicional) | PENDIENTE |
| P13.3 | Lema 6.1 de Zhang (`ℤ[i]`, `J_ℚ ≤ J_ℤ ≤ J_01`, cobertura `≤ B/2`) | PENDIENTE (aritmética exacta; viable en el núcleo) |
| P13.4 | ECDLP (constantes `2√2`, cota `κ ≥ 2√Av`) | PENDIENTE |
| P13.5 | PQC (auditoría de estándares NIST-2024) | fuera del alcance Lean ([VERIFICADO-COMPUTACIONAL]) |

### F14 — Modelo de computación y complejidad

| id | ítem | estado |
|---|---|---|
| P14.1 | máquina de pila de coste unitario (`St`, `Op`, `Cond`, `Prog`, `run`, `cost`, `iterCost_le`) | **LISTO** |
| P14.2 | clases y reducciones; `P ⊆ NP`, `P ⊆ coNP`; ejemplo no trivial en P | **LISTO** |
| P14.3 | codificación `CNF ↔ Word` y **`SAT ∈ NP`** | **LISTO** (`satVerifier_inst_sat`, `verLang_inNP`) |
| P14.4 | **Cook–Levin: `SAT` es NP-completo** | **EN CURSO** — etapas 1–4b-4 (trancha 3) de 7 |
| P14.5 | `R ⊆ U(F)` es coNP-completo (Teo 7.3) y verificación de DSOP (Cor 7.4) con el modelo | PENDIENTE (falta P14.4 o una reducción directa) |
| P14.6 | Teo 4.3 en forma de mínimo y Teo 7.4 (colapso) | **EN CURSO**: el mínimo y la parte `P` del colapso están LISTOS; la parte `PH = P` (Toda) no es enunciable en el modelo (no hay `Σₖᵖ` / PH) |
| P14.7 | Teo 7.2 de normalización certificada (`P = NP` condicional) | PENDIENTE |

#### P14.4 — detalle de Cook–Levin

| etapa | módulo(s) | contenido | estado |
|---|---|---|---|
| 1 | `Machine` | máquina de pasos elementales con pila de marcos, `reach_exec`, cota de pasos | **LISTO** |
| 2 | `CompileMachine` | compilación a código plano (`pc`, pila de contadores), `flat_exec` | **LISTO** |
| 3 | `Config` | configuración como vector de bits (`cfgLen L D`), `decCfg_enc`, `encCfg_inj`, `reachI_stepCfg` | **LISTO** |
| 4a | `Tableau` | cláusulas estructurales de fila, **`rowOK_iff`**, despacho unario (`unary_val_iff`, `pc_val_iff`) | **LISTO** |
| 4b-pre | `Circuit`, `Builder` | puertas y Tseitin (**`tseitin_sat_iff`**), marco composicional (**`var_agree`**) | **LISTO** |
| 4b-1 | `Trans` | despacho por contador (`isPc_iff_pc`, `jmp_row`) | **LISTO** |
| 4b-2 | `Mux` | mux unario (**`muxGates_val`**, `orChain_val`, `selGates_val`) | **LISTO** |
| 4b-3 | `Dispatch` | ensamblado por instrucción (**`dispatch_row`**, `isPc_onehot`) | **LISTO** |
| 4b-4 | `Branch`, `BranchMux`, `BranchTape` | trancha 1: 12 ramas de registro (`asgGates_spec`, `branch_generic`); trancha 2: 7 ramas con lectura a posición variable (`readGates_val`, `branch_at`); trancha 3: 9 ramas que escriben en las cintas (`asgZones`, `branch_zones`, `wf_push_desborda`) | **EN CURSO**: falta la trancha 4 |
| 4b-4 (trancha 4) | — | ramas de control: `br c e` (5 condensados y `readEnd`), `enter`, `enterB`, `loopStep` | PENDIENTE |
| 4b-5 | — | constructor de CNF con cota `IsPolyComputable` | PENDIENTE |
| 4b-6 | — | corrección global (la CNF es satisfacible ⇔ hay testigo que acepta), con `WF` preservada por `stepCfg` | PENDIENTE |
| 4b-7 | — | ensamblaje: `NPHard satLang`, `InNPComplete satLang` | PENDIENTE |

### Física riveriana (`FisicaSelector`, `FisicaFases`, `FisicaCierre`)

Capa **algebraica y discreta** del tratado *Fisica Riveriana*, en `ℚ`/`ℤ`/`List`/`Nat`
(82 teoremas, 22 definiciones):

- **Selector** — salto interfacial `[X] = X₊ − X₋` (lineal, antisimétrico), `σ = ±1` con
  `σ² = 1`, parametrización del simplex (`Σθ = 1`, `θ₁/θ₃ = a`), métrica simplecial
  inducida en el caso mínimo `Ĝ = δ`: **`detG_simplecial`** (`det G = θ₁θ₂θ₃`) y
  **`forma_cuadratica_positiva`** (Lema 5.3); conteo de potencias (Def. 6.4 / G.1).
- **Fases** — potencial de Landau (`landauD_factor`), **`bifurcacion_sobre_critico`**
  (Prop. 5.10(i)), `bifurcacion_bajo_critico` y su recíproco, **`ramas_estables_abajo`**,
  **`masa_critica_cuadrada`** (Cor. 5.13), **`disipacion_cosmologica`** (Teo. 5.7),
  `energia_no_creciente`.
- **Cierre** — `list_has_min` (Teo. F.2), módulo de certificación
  (`banco_certificado_cero`), **`residuo_cierre_cero_iff`** (Prop. 9.3),
  **`gris_inclusion`** (Prop. 7.4), superficie de falsación, e **índice 1D**:
  `indice_uno`, `indice_menos_uno`, **`indice_no_nulo_iff_cambio`** (Teo. 4.3, Cor. 4.4,
  Teo. C.2).

Capa **analítica** (`analitico/`, lib `Analitico`; importa Mathlib `v4.37.1`):
`FisicaAnalitica.lean` (328 líneas, 21 teoremas: Lema 3.5 BPS, Lema 4.2 modos cero,
solitón, softmax en `ℝ`) e `IndiceFredholm.lean` (328 líneas, 23 teoremas: `kerQ_unico`,
núcleos disjuntos, `indice_formula_C2`, `∫ cosh^{−2m} < ∞`, `teorema_C2_soliton`).
Ambos auditados (34 y 28 `#print axioms`) con los mismos tres axiomas estándar.
`lake build Analitico` → exit 0, 5 845 jobs.

**No** se formaliza ni se reclama: teoría de operadores de Fredholm sobre `H¹(ℝ) → L²(ℝ)`,
no normalizabilidad de `ψ₋` en el solitón, reducción de Schur con gap (ap. D), `D_KL`
(ap. F/K), seguimiento adiabático (Teo. 5.15).

### Computación clónica (`Clonic`)

Parte finitaria exacta de *Computación Clónica*: distribución codificada por masas enteras
(`totW`, `massW`, probabilidad ≤ 1, complementario), selector binario
(`selector_count`), ronda darwiniana (`darwin_total`, `darwin_success_mul`), mayoría de 3,
iteración exacta `d^(2^t)` (`failIter_eq`, `succIter_add`), ley uniforme ⇔ `satCount`,
pushforward por fibras y selección condicionada, ronda darwiniana exacta e iterada
(`massW_darwinIter_G`), contracción exacta (`evalStep`, `countP_sib_phi`), LOGOS con
alternancia arbitraria de cuantificadores (`QT`, `redQ`, `runQ_sem`, `runQ_all`) y
negabinario (`wval`, `wval_horner`, `wval_eq_pn`, `wval_inj`).

---

## Notas metafórmales que afectan la lectura

1. **Modelo de complejidad**: máquina de pila con coste unitario (operaciones elementales
   finitas, `seq`, `ift`, `rep`, `repN`), no una máquina de Turing literal; `repN` sólo
   admite cotas de longitud (`Bound`), de modo que las cotas de tiempo no son vacuas.
2. **Cierre de P por `∩`/`∪`**: la única operación que toca `input` es `Op.swapInAux`, así
   que el cierre se demuestra bajo la disciplina sintáctica `Prog.noSwap`
   (`ComplexityInter`). **No** se afirma el cierre sin disciplina.
3. **Codificación en unario** de los números de la configuración (`pc`, cursores,
   contadores) y longitud en unario delante de cada cinta: es lo que hace local la
   transición y hace inyectiva la codificación (`decCfg_enc`).
4. **Física riveriana y Computación clónica**: los enunciados de Lean son *traducciones* al
   lenguaje discreto. `[DEMOSTRADO]` se refiere al enunciado de Lean escrito; su lectura
   como el resultado del tratado es `[MODELO]`.
5. **Mathlib**: todo lo de `Riveros/` importa sólo `Init`. `analitico/` es la única parte
   que necesita Mathlib (`v4.37.1`): es la lib `Analitico` (`lake build Analitico`) y queda
   fuera de `defaultTargets`, así que `lake build` compila sólo `Riveros`.
