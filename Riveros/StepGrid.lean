import Riveros.StepBranch

/-!
# P14.4 (etapa 4b-6, parte 2) — La rejilla del tableau: paso `|gs|` y la traza

Cada fila ocupa `cfgLen L D` bits, pero el circuito de paso `gs = stepCircuit L D code`
tiene `|gs| = |área| + cfgLen*(4*(L+1)-1) + cfgLen` puertas: **mucho más** que `cfgLen`.

## El defecto que se cierra aquí

`tableauCnf` (ronda 49) desplazaba el bloque de paso `j` con paso `cfgLen`: las puertas de
la etapa `j` caían en `(j+1)*cfgLen + k` y pisaban las filas `j+1, j+2, …`. Esta parte
introduce el **paso `P`** de la rejilla:

- la fila `j` es la ventana `readBits (cfgLen) (j*P) v` (`rowAtP`);
- las puertas de la etapa `j` caen en `j*P + cfgLen + k` (`rows_glueP`);
- con `P = |gs|`, las `cfgLen` **últimas** puertas de la etapa `j` (la recogida) caen en
  `j*P + cfgLen + (|gs| - cfgLen) + i = (j+1)*P + i`, es decir **exactamente en la fila
  `j+1`**: la recogida *es* la fila siguiente y el pegado es una identificación de
  variables, sin cláusulas de enlace.

## Lo que se cierra

1. La capa con paso `P`: `rowAtP`, `rowsCnfP`/`cnfSat_rowsCnfP`, `rowsCnfP_litsLt`,
   `acceptClausesP`/`accept_row_pcP`, `rowOK_of_wordClausesP`, `rows_glueP`,
   `tableauCnfP`, `tableauCnfP_parts` y **`tableau_rowsP`** (las cuatro condiciones).
2. **`row_step_bits` / `row_step`**: con `P = |stepCircuit L D code|`, satisfacer el Tseitin
   de la etapa `j` obliga a que la fila `j+1` sea `encCfg (stepPure code (decCfg x_j))`.
3. **`tableauP_trace`**: si la CNF del tableau se satisface, la fila 0 es la configuración
   inicial y hay sala a lo largo de las filas `0..T-1`, la fila `j` es
   `encCfg (citer j (stepPure code) (initCfg s0))` para todo `j ≤ T`.
4. **`tableauP_accepts`**: si además la fila `T` tiene contador `endPc`, entonces la
   máquina **acepta en `T` pasos**.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Fuente: P14.4 etapa 4b-6
(plan `docs/PLAN_PRUEBAS_LEAN.md`).
-/

namespace Riveros.Cx

/-! ## 1. La fila `j` con paso `P` -/

/-- La ventana de la fila `j`: los `cfgLen L D` bits a partir de `j * P`. -/
def rowAtP (L D P j : Nat) (v : Word) : Word :=
  readBits (cfgLen L D) (j * P) v

theorem rowAtP_length (L D P j : Nat) (v : Word) : (rowAtP L D P j v).length = cfgLen L D :=
  readBits_length' _ _ _

/-- La CNF de las `T + 1` filas con paso `P`. -/
def rowsCnfP (L D P T : Nat) : Cnf :=
  (List.range (T + 1)).flatMap (fun j => shiftCnf (j * P) (formClauses L D))

/-- **Satisfacción de las filas con paso `P`**: cada ventana es una fila válida. -/
theorem cnfSat_rowsCnfP {L D P T : Nat} {v : Word} :
    cnfSat (rowsCnfP L D P T) v = true
      ↔ ∀ j, j < T + 1 → rowOK L D (rowAtP L D P j v) = true := by
  unfold rowsCnfP
  rw [cnfSat_flatMap, List.all_eq_true]
  constructor
  · intro h j hj
    have h1 := h j (List.mem_range.mpr hj)
    rw [cnfSat_shiftCnf] at h1
    have h2 : cnfSat (formClauses L D) (rowAtP L D P j v) = true := by
      unfold rowAtP
      rw [← cnfSatAt_formClauses]
      exact h1
    unfold rowOK
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨rowAtP_length L D P j v, h2⟩
  · intro h j hj
    rw [List.mem_range] at hj
    rw [cnfSat_shiftCnf]
    have h1 := h j hj
    unfold rowOK at h1
    rw [Bool.and_eq_true, beq_iff_eq] at h1
    rw [cnfSatAt_formClauses]
    exact h1.2

/-- Cláusulas de aceptación con paso `P`. -/
def acceptClausesP (L _D P T endPc : Nat) : Cnf :=
  wordClauses (T * P) (unary (L + 1) endPc)

/-- **Aceptación con paso `P`**: la fila `T` tiene contador `endPc`. -/
theorem accept_row_pcP {L D P T endPc : Nat} {v : Word}
    (h : cnfSat (acceptClausesP L D P T endPc) v = true) (hend : endPc ≤ L) :
    (decCfg L D (rowAtP L D P T v)).pc = endPc := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hbits : ∀ i, i < L + 1 → v.getD (T * P + i) false = decide (i < endPc) := by
    intro i hi
    have h1 := (wordClauses_sat (T * P) (unary (L + 1) endPc) v).mp h i
      (by rw [unary_length]; exact hi)
    rw [unary_getD hi] at h1
    exact h1
  have hrow : ∀ i, i < L + 1 → (rowAtP L D P T v).getD i false = decide (i < endPc) := by
    intro i hi
    unfold rowAtP
    rw [readBits_getD_lt _ _ i v (by omega)]
    exact hbits i hi
  have hpc : (decCfg L D (rowAtP L D P T v)).pc
      = decUnaryAt (L + 1) 0 (rowAtP L D P T v) := rfl
  rw [hpc]
  rw [decUnaryAt_eq (off := 0) (k := endPc) (fun i hi => by
    rw [Nat.zero_add]; exact hrow i hi)]
  exact Nat.min_eq_right (by omega)

/-- **La fila 0 queda forzada** (paso `P`): si las filas son válidas y la familia fija la
ventana 0 con `w`, entonces `w` es una fila válida. -/
theorem rowOK_of_wordClausesP {L D P T : Nat} {v w : Word}
    (hrows : cnfSat (rowsCnfP L D P T) v = true) (hw : w.length = cfgLen L D)
    (hforce : cnfSat (wordClauses 0 w) v = true) : rowOK L D w = true := by
  have h0 : rowOK L D (rowAtP L D P 0 v) = true :=
    (cnfSat_rowsCnfP.mp hrows) 0 (Nat.succ_pos T)
  have hagree : ∀ i, i < cfgLen L D → v.getD (0 + i) false = w.getD (0 + i) false := by
    intro i hi
    have := (wordClauses_sat 0 w v).mp hforce i (by omega)
    rw [Nat.zero_add] at this ⊢
    exact this
  have heq : rowAtP L D P 0 v = w := by
    unfold rowAtP
    rw [Nat.zero_mul, readBits_eq_of_agree hagree, readBits_zero_self hw]
  rw [← heq]
  exact h0

/-! ## 2. El pegado con paso `P` -/

/-- **El pegado entre filas con paso `P`**: si el Tseitin del circuito (aridad `cfgLen`)
desplazado `j * P` se satisface, la variable `j*P + cfgLen + k` vale la puerta `k`
evaluada sobre la fila `j`. -/
theorem rows_glueP {L D P j : Nat} {gs : List Gate} {v : Word}
    (hwf : ∀ k (hk : k < gs.length), ∀ i ∈ (gs[k]'hk).refs, i < cfgLen L D + k)
    (h : cnfSat (shiftCnf (j * P) (tseitinGates (cfgLen L D) gs)) v = true) :
    ∀ k (_hk : k < gs.length),
      v.getD (j * P + (cfgLen L D + k)) false
        = (vars (rowAtP L D P j v) gs).getD (cfgLen L D + k) false := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Nat, δ = j * P := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Word, W = readBits (cfgLen L D + gs.length) δ v := ⟨_, rfl⟩
  have hsat : cnfSat (tseitinGates (cfgLen L D) gs) W = true := by
    rw [hW, ← cnfSatAt_eq_cnfSat_readBits (tseitinGates_litsLt hwf) δ v]
    rw [← cnfSat_shiftCnf, hδ]
    exact h
  have hweq := tseitinGates_force hsat
  have hlen : (rowAtP L D P j v).length = cfgLen L D := rowAtP_length L D P j v
  have hagree := agree_of_gateEqs (gs := gs) (x := rowAtP L D P j v) (w := W) hlen
    (by
      intro i hi
      rw [hW, readBits_getD_lt _ _ i v (by omega)]
      have hrow : (rowAtP L D P j v).getD i false = v.getD (j * P + i) false := by
        unfold rowAtP; rw [readBits_getD_lt _ _ i v (by omega)]
      rw [hrow, ← hδ])
    (fun k hk => hweq k hk)
    (by intro k hk i hi; have h := hwf k hk i hi; omega)
    gs.length (Nat.le_refl _)
  intro k _hk
  have hpos : j * P + (cfgLen L D + k) = δ + (cfgLen L D + k) := by rw [hδ]
  rw [hpos]
  rw [← readBits_getD_lt (cfgLen L D + gs.length) δ (cfgLen L D + k) v (by omega), ← hW]
  exact hagree (cfgLen L D + k) (by omega)

/-! ## 3. La CNF del tableau con paso `|gs|` -/

/-- **La CNF del tableau con paso `|gs|`**: forma de cada fila, ecuaciones de paso
desplazadas `j * |gs|`, fila inicial forzada y aceptación. -/
def tableauCnfP (L D T endPc : Nat) (gs : List Gate) (w0 : Word) : Cnf :=
  rowsCnfP L D gs.length T
  ++ (List.range T).flatMap (fun j => shiftCnf (j * gs.length) (tseitinGates (cfgLen L D) gs))
  ++ wordClauses 0 w0
  ++ acceptClausesP L D gs.length T endPc

/-- **Trocear la CNF del tableau**: de la satisfacción se extraen sus cuatro familias. -/
theorem tableauCnfP_parts {L D T endPc : Nat} {gs : List Gate} {w0 : Word} {v : Word}
    (h : cnfSat (tableauCnfP L D T endPc gs w0) v = true) :
    cnfSat (rowsCnfP L D gs.length T) v = true
    ∧ (∀ j, j < T →
        cnfSat (shiftCnf (j * gs.length) (tseitinGates (cfgLen L D) gs)) v = true)
    ∧ cnfSat (wordClauses 0 w0) v = true
    ∧ cnfSat (acceptClausesP L D gs.length T endPc) v = true := by
  unfold tableauCnfP at h
  rw [cnfSat_append, Bool.and_eq_true] at h
  obtain ⟨h1, hacc⟩ := h
  rw [cnfSat_append, Bool.and_eq_true] at h1
  obtain ⟨h2, hinit⟩ := h1
  rw [cnfSat_append, Bool.and_eq_true] at h2
  obtain ⟨hrows, hstep⟩ := h2
  refine ⟨hrows, ?_, hinit, hacc⟩
  intro j hj
  rw [cnfSat_flatMap, List.all_eq_true] at hstep
  exact hstep j (List.mem_range.mpr hj)

/-- **Lo que la CNF del tableau con paso `|gs|` obliga**: (i) cada fila es válida;
(ii) cada fila `j+1` contiene los valores de las puertas sobre la fila `j`; (iii) la fila
inicial es válida; (iv) el contador de la última fila es `endPc`. -/
theorem tableau_rowsP {L D T endPc : Nat} {gs : List Gate} {w0 : Word} {v : Word}
    (hwf : ∀ k (hk : k < gs.length), ∀ i ∈ (gs[k]'hk).refs, i < cfgLen L D + k)
    (hend : endPc ≤ L) (hw0 : w0.length = cfgLen L D)
    (h : cnfSat (tableauCnfP L D T endPc gs w0) v = true) :
    (∀ j, j < T + 1 → rowOK L D (rowAtP L D gs.length j v) = true)
    ∧ (∀ j, j < T → ∀ k (_hk : k < gs.length),
        v.getD (j * gs.length + (cfgLen L D + k)) false
          = (vars (rowAtP L D gs.length j v) gs).getD (cfgLen L D + k) false)
    ∧ rowOK L D w0 = true
    ∧ (decCfg L D (rowAtP L D gs.length T v)).pc = endPc := by
  obtain ⟨hrows, hstep, hinit, hacc⟩ := tableauCnfP_parts h
  exact ⟨cnfSat_rowsCnfP.mp hrows,
    fun j hj k hk => rows_glueP hwf (hstep j hj) k hk,
    rowOK_of_wordClausesP hrows hw0 hinit,
    accept_row_pcP hacc hend⟩

/-! ## 4. El paso de fila: la fila `j + 1` es el paso del circuito sobre la fila `j` -/

/-- Las `cfgLen` últimas puertas del circuito de paso son su recogida:
`|stepCircuit| = |área| + cfgLen*(4*(L+1)-1) + cfgLen`. -/
theorem stepCircuit_gates_eq {L D : Nat} (hL : 1 ≤ L) (code : Nat → Instr) :
    (stepCircuit L D code).length
      = (branchArea L D code).flatten.length + cfgLen L D * (4 * (L + 1) - 1)
        + cfgLen L D := by
  rw [stepCircuit_length L D hL code, branchArea_flatten_length L D hL code]

/-- **El bit `k` de la fila `j + 1`** es el bit `k` de `encCfg (stepPure code (decCfg x_j))`
cuando la etapa `j` del Tseitin se satisface. -/
theorem row_step_bits {L D : Nat} (hL : 1 ≤ L) (hD : 1 ≤ D) (code : Nat → Instr)
    {v : Word} {j : Nat}
    (hrow : rowOK L D (rowAtP L D (stepCircuit L D code).length j v) = true)
    (hroom : ∀ t, t ≤ L →
      Room L D (decCfg L D (rowAtP L D (stepCircuit L D code).length j v)) (code t))
    (hstep : cnfSat (shiftCnf (j * (stepCircuit L D code).length)
        (tseitinGates (cfgLen L D) (stepCircuit L D code))) v = true) :
    ∀ k, k < cfgLen L D →
      v.getD ((j + 1) * (stepCircuit L D code).length + k) false
        = (encCfg L D (stepPure code
            (decCfg L D (rowAtP L D (stepCircuit L D code).length j v)))).getD k false := by
  have hwf := stepCircuit_wf (L := L) (D := D) hL hD hrow code hroom
  have hspec := stepCircuit_spec (L := L) (D := D) hL hD hrow code hroom
  have hglue := rows_glueP (L := L) (D := D) (P := (stepCircuit L D code).length)
    (j := j) (gs := stepCircuit L D code) (v := v) hwf hstep
  have hlen := stepCircuit_gates_eq (L := L) (D := D) hL code
  have hxlen : (rowAtP L D (stepCircuit L D code).length j v).length = cfgLen L D :=
    rowAtP_length _ _ _ _ _
  intro k hk
  have hkk : (branchArea L D code).flatten.length + cfgLen L D * (4 * (L + 1) - 1) + k
      < (stepCircuit L D code).length := by omega
  have hgate := hglue ((branchArea L D code).flatten.length
    + cfgLen L D * (4 * (L + 1) - 1) + k) hkk
  have hidx : (j + 1) * (stepCircuit L D code).length + k
      = j * (stepCircuit L D code).length + (cfgLen L D
          + ((branchArea L D code).flatten.length + cfgLen L D * (4 * (L + 1) - 1) + k)) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hidx, hgate]
  rw [show cfgLen L D + ((branchArea L D code).flatten.length
        + cfgLen L D * (4 * (L + 1) - 1) + k)
      = (rowAtP L D (stepCircuit L D code).length j v).length
          + (branchArea L D code).flatten.length
          + cfgLen L D * (4 * (L + 1) - 1) + k from by
    rw [rowAtP_length]; omega]
  exact hspec.2 k hk

/-- **El paso de fila**: con paso `P = |stepCircuit L D code|`, la fila `j + 1` es
exactamente `encCfg (stepPure code (decCfg x_j))`. -/
theorem row_step {L D : Nat} (hL : 1 ≤ L) (hD : 1 ≤ D) (code : Nat → Instr)
    {v : Word} {j : Nat}
    (hrow : rowOK L D (rowAtP L D (stepCircuit L D code).length j v) = true)
    (hroom : ∀ t, t ≤ L →
      Room L D (decCfg L D (rowAtP L D (stepCircuit L D code).length j v)) (code t))
    (hstep : cnfSat (shiftCnf (j * (stepCircuit L D code).length)
        (tseitinGates (cfgLen L D) (stepCircuit L D code))) v = true) :
    rowAtP L D (stepCircuit L D code).length (j + 1) v
      = encCfg L D (stepPure code
          (decCfg L D (rowAtP L D (stepCircuit L D code).length j v))) := by
  have hbits := row_step_bits (L := L) (D := D) hL hD code (j := j) hrow hroom hstep
  have h := readBits_congr (v := v)
    (w := encCfg L D (stepPure code
      (decCfg L D (rowAtP L D (stepCircuit L D code).length j v))))
    ((j + 1) * (stepCircuit L D code).length) 0
    (fun i hi => by rw [Nat.zero_add]; exact hbits i hi)
  show readBits (cfgLen L D) ((j + 1) * (stepCircuit L D code).length) v
      = encCfg L D (stepPure code
          (decCfg L D (rowAtP L D (stepCircuit L D code).length j v)))
  rw [h, readBits_zero_self (encCfg_length L D _)]

/-! ## 5. La traza: la fila `j` es la configuración a los `j` pasos -/

/-- Iterar un paso por delante o por detrás da lo mismo. -/
theorem citer_succ (f : Cfg → Cfg) : (k : Nat) → (c : Cfg) →
    citer (k + 1) f c = f (citer k f c)
  | 0, c => rfl
  | k + 1, c => by
      show citer (k + 1) f (f c) = f (citer (k + 1) f c)
      rw [citer_succ f k (f c)]
      rfl

/-- **La traza del tableau**: si la CNF del tableau se satisface, la fila 0 es la
configuración inicial y hay sala a lo largo de las filas `0..T-1`, entonces la fila `j` es
la codificación de la configuración alcanzada en `j` pasos, y ésta es bien formada. -/
theorem tableauP_trace {L D T endPc : Nat} (hL : 1 ≤ L) (hD : 1 ≤ D)
    (code : Nat → Instr) (s0 : St) {v : Word} {w0 : Word}
    (h : cnfSat (tableauCnfP L D T endPc (stepCircuit L D code) w0) v = true)
    (hw0 : w0 = encCfg L D (initCfg s0)) (hw0len : w0.length = cfgLen L D)
    (hwf0 : WF L D (initCfg s0))
    (hroom : ∀ j, j < T → ∀ t, t ≤ L →
      Room L D (decCfg L D (rowAtP L D (stepCircuit L D code).length j v)) (code t)) :
    ∀ j, j ≤ T →
      rowAtP L D (stepCircuit L D code).length j v
          = encCfg L D (citer j (stepPure code) (initCfg s0))
        ∧ WF L D (citer j (stepPure code) (initCfg s0)) := by
  obtain ⟨hrows, hstep, hinit, _hacc⟩ :=
    tableauCnfP_parts (gs := stepCircuit L D code) h
  have hrowsAll : ∀ j, j < T + 1 →
      rowOK L D (rowAtP L D (stepCircuit L D code).length j v) = true :=
    cnfSat_rowsCnfP.mp hrows
  have hbase : rowAtP L D (stepCircuit L D code).length 0 v
      = encCfg L D (initCfg s0) := by
    have hagree : ∀ i, i < cfgLen L D → v.getD (0 + i) false = w0.getD (0 + i) false := by
      intro i hi
      have := (wordClauses_sat 0 w0 v).mp hinit i (by omega)
      rw [Nat.zero_add] at this ⊢
      exact this
    have heq : rowAtP L D (stepCircuit L D code).length 0 v = w0 := by
      unfold rowAtP
      rw [Nat.zero_mul, readBits_eq_of_agree hagree, readBits_zero_self hw0len]
    rw [heq]
    exact hw0
  intro j
  induction j with
  | zero =>
      intro _
      exact ⟨hbase, hwf0⟩
  | succ j ih =>
      intro hj
      have hjT : j < T := by omega
      obtain ⟨hprev, hwfprev⟩ := ih (by omega)
      have hrow := hrowsAll j (by omega)
      have hstepj := hstep j hjT
      have hroomj := hroom j hjT
      have hdec : decCfg L D (rowAtP L D (stepCircuit L D code).length j v)
          = citer j (stepPure code) (initCfg s0) := by
        rw [hprev, decCfg_enc hwfprev]
      have hnext := row_step (L := L) (D := D) hL hD code (j := j) hrow hroomj hstepj
      have hroom' : ∀ t, t ≤ L →
          Room L D (citer j (stepPure code) (initCfg s0)) (code t) := by
        intro t ht
        rw [← hdec]
        exact hroomj t ht
      have hwfnext : WF L D (stepPure code (citer j (stepPure code) (initCfg s0))) := by
        have hpcj : (citer j (stepPure code) (initCfg s0)).pc ≤ L := hwfprev.1
        rw [stepPure_eq_stepI (rfl : code (citer j (stepPure code) (initCfg s0)).pc
          = code (citer j (stepPure code) (initCfg s0)).pc)]
        exact wf_stepI hwfprev (code (citer j (stepPure code) (initCfg s0)).pc)
          (hroom' _ hpcj)
      refine ⟨?_, ?_⟩
      · rw [hnext, hdec, citer_succ]
      · rw [citer_succ (stepPure code) j (initCfg s0)]
        exact hwfnext

/-! ## 6. La aceptación: hay testigo que acepta -/

/-- **La máquina acepta**: si la CNF del tableau se satisface, la fila inicial es la
configuración inicial, hay sala a lo largo de las filas y la última fila tiene contador
`endPc`, entonces la configuración alcanzada en `T` pasos tiene contador `endPc`. -/
theorem tableauP_accepts {L D T endPc : Nat} (hL : 1 ≤ L) (hD : 1 ≤ D)
    (code : Nat → Instr) (s0 : St) {v : Word} {w0 : Word}
    (hend : endPc ≤ L)
    (h : cnfSat (tableauCnfP L D T endPc (stepCircuit L D code) w0) v = true)
    (hw0 : w0 = encCfg L D (initCfg s0)) (hw0len : w0.length = cfgLen L D)
    (hwf0 : WF L D (initCfg s0))
    (hroom : ∀ j, j < T → ∀ t, t ≤ L →
      Room L D (decCfg L D (rowAtP L D (stepCircuit L D code).length j v)) (code t)) :
    (citer T (stepPure code) (initCfg s0)).pc = endPc := by
  obtain ⟨_hrows, _hstep, _hinit, hacc⟩ :=
    tableauCnfP_parts (gs := stepCircuit L D code) h
  have hpcT : (decCfg L D (rowAtP L D (stepCircuit L D code).length T v)).pc = endPc :=
    accept_row_pcP hacc hend
  obtain ⟨htrace, hwftrace⟩ :=
    tableauP_trace (L := L) (D := D) (T := T) (endPc := endPc) hL hD code s0
      h hw0 hw0len hwf0 hroom T (Nat.le_refl T)
  have hdecT : decCfg L D (rowAtP L D (stepCircuit L D code).length T v)
      = citer T (stepPure code) (initCfg s0) := by
    rw [htrace, decCfg_enc hwftrace]
  rw [← hdecT]
  exact hpcT

/-! ## 7. No vacuidad: la rejilla sobre la fila de juguete -/

/-- Con paso 32 la fila 0 es la fila de juguete. -/
example : rowAtP 2 1 32 0 (encCfg 2 1 exCfg) = encCfg 2 1 exCfg := by
  unfold rowAtP
  rw [Nat.zero_mul, readBits_zero_self (encCfg_length 2 1 exCfg)]

/-- El paso del circuito de `pop` con `L = 2`, `D = 1`: `|área| = 3*32`, de modo que
`|stepCircuit| = 96 + 32*11 + 32 = 480`. -/
example : (stepCircuit 2 1 (fun _ => Instr.doOp Op.pop)).length = 480 := by
  rw [stepCircuit_length 2 1 (by decide) (fun _ => Instr.doOp Op.pop)]
  decide

/-- El paso de la rejilla es mayor que una fila: las puertas de la etapa `j` no pisan la
fila `j` (sólo la recogida coincide con la fila `j+1`). -/
example : cfgLen 2 1 ≤ (stepCircuit 2 1 (fun _ => Instr.doOp Op.pop)).length := by
  rw [stepCircuit_length 2 1 (by decide) (fun _ => Instr.doOp Op.pop)]
  decide

/-- `citer` de un paso es el paso. -/
example : citer 1 (stepPure (fun _ => Instr.jmp 0)) exCfg
    = stepPure (fun _ => Instr.jmp 0) exCfg := rfl

end Riveros.Cx
