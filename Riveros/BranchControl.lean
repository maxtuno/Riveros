import Riveros.BranchTape

/-!
# P14.4 (etapa 4b-4, trancha 4) — Las ramas de control

Las tranchas 1–3 cerraron las 28 ramas `doOp` (registros, lecturas a posición variable y
escrituras en las cintas). Esta trancha empieza las **instrucciones de control**:

* `Instr.br c e` — bifurcación condicional: `pc := if cond then pc+1 else e`;
* (siguiente) `Instr.enter k e`, `Instr.enterB b e`, `Instr.loopStep e bp`.

## Lo nuevo que hace falta

Las ramas `doOp` sólo tocaban `pc` (siempre `+1`), cursores, banderas y cintas. Las de
control tocan **la pila `cs`** (cantidad de celdas y sus valores unarios) y el contador de
programa deja de ser `+1` para volverse condicional. Dos piezas nuevas:

1. **Bloque de puertas arbitrario** (`asgGateList` + `asgGateList_spec`): generaliza
   `asgGates` de `BVal` (constante/copia/negación/conjunción/disfunción de *bits de la
   fila*) a **puertas cualesquiera** con referencias a `vars x gs`, de modo que una rama
   puede usar variables auxiliares (la negación de la condición, las conjunciones del
   selector, el mux de lectura). El invariante `GateSpec` y la lectura de la variable
   `x.length + gs.length + i` son los mismos que en `asgGates_spec`.
2. **El contador condicional** (`pcSelGate`): el bit `i` de `if cond then pc+1 else e` es
   una puerta de dos entradas (`conj`/`disj` con la condición y su negación), con la
   puerta auxiliar `¬cond` al principio del bloque.

## Secciones

1. **`asgGateList` / `asgGateList_spec`**: el bloque de puertas general.
2. **`pcConstGate` / `pcSelGate`**: el campo `pc` constante y condicional.
3. **`branch_br_core`**, **`branch_br_pos`**, **`branch_br_neg`**: la rama `br`.
4. **`brCondBlock`** y los cinco condensados de un bit (`outIs`, `flagIs`, `accIs`,
   `auxEmpty`, `readLt`).

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Fuente: P14.4 etapa 4b-4
(plan `docs/PLAN_PRUEBAS_LEAN.md`), semántica en `CompileMachine.istepI` y
`Config.encCfg`/`decCfg`.
-/

namespace Riveros.Cx

/-! ## 1. El bloque de puertas general -/

/-- Bloque de `n` puertas arbitrarias: la puerta `i` calcula el bit `i` de la fila
siguiente. -/
def asgGateList (n : Nat) (f : Nat → Gate) : List Gate := (List.range n).map f

theorem asgGateList_length (n : Nat) (f : Nat → Gate) : (asgGateList n f).length = n := by
  simp [asgGateList]

theorem asgGateList_succ (n : Nat) (f : Nat → Gate) :
    asgGateList (n + 1) f = asgGateList n f ++ [f n] := by
  simp [asgGateList, List.range_succ, List.map_append]

/-- **El bloque de asignación (general)**: si las referencias de `f i` caen en
`vars x gs`, el bloque conserva `GateSpec` y la variable `x.length + gs.length + i` vale
la evaluación de la puerta `f i` en `vars x gs`. -/
theorem asgGateList_spec (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (n : Nat)
    (f : Nat → Gate)
    (hfit : ∀ i, i < n → ∀ k, k ∈ (f i).refs → k < x.length + gs.length) :
    GateSpec x (gs ++ asgGateList n f)
    ∧ ∀ i, (hi : i < n) →
        (vars x (gs ++ asgGateList n f)).getD (x.length + gs.length + i) false
          = (f i).eval (fun k => (vars x gs).getD k false) := by
  induction n with
  | zero =>
      refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      simpa [asgGateList] using hgs
  | succ n ih =>
      obtain ⟨hspec, hval⟩ := ih (fun i hi => hfit i (by omega))
      rw [asgGateList_succ]
      have hassoc : gs ++ (asgGateList n f ++ [f n])
          = (gs ++ asgGateList n f) ++ [f n] := (List.append_assoc _ _ _).symm
      rw [hassoc]
      have hspec2 : GateSpec x ((gs ++ asgGateList n f) ++ [f n]) := by
        refine ⟨gateOK_extend hspec.1 hspec.2 ?_, gateWFList_extend hspec.2 ?_⟩
        · intro k hk
          have h1 := hfit n (Nat.lt_succ_self n) k hk
          rw [List.length_append, asgGateList_length]
          omega
        · intro k hk
          have h1 := hfit n (Nat.lt_succ_self n) k hk
          rw [List.length_append, asgGateList_length]
          omega
      refine ⟨hspec2, fun i hi => ?_⟩
      by_cases hlt : i < n
      · have hidx : x.length + gs.length + i < x.length + (gs ++ asgGateList n f).length := by
          rw [List.length_append, asgGateList_length]; omega
        rw [getD_vars_append_single x (gs ++ asgGateList n f) (f n) hidx]
        exact hval i hlt
      · have he : n = i := by omega
        subst he
        have hnew := getD_vars_append_single_new x (gs ++ asgGateList n f) (f n)
        rw [List.length_append, asgGateList_length] at hnew
        rw [Nat.add_assoc, hnew]
        apply Gate.eval_congr
        intro k hk
        have hk' : k < (vars x gs).length := by
          rw [vars_length]; exact hfit n (Nat.lt_succ_self n) k hk
        exact vars_append_getD x gs (asgGateList n f) k hk'

/-! ## 2. El campo `pc`: constante y condicional -/

/-- Puerto del bit `i` de un contador de programa constante `e` (unario de `L+1` bits). -/
def pcConstGate (e i : Nat) : Gate := Gate.const (decide (i < e))

theorem pcConstGate_eval {v : Nat → Bool} {e i : Nat} :
    (pcConstGate e i).eval v = decide (i < e) := rfl

theorem pcConstGate_refs {e i k : Nat} (hk : k ∈ (pcConstGate e i).refs) : False := by
  simp [pcConstGate, Gate.refs] at hk

/-- Puerto del bit `i` del contador `if cond then pc+1 else e`, con `cp` la posición de la
condición y `ncp` la de su negación.

* `i = 0`: `cond ∨ (e ≥ 1)` (si `e = 0` es la condición; si no, constante `true`);
* `1 ≤ i < e`: `¬cond ∨ [i-1 < pc]` (`disj ncp (i-1)`);
* `i ≥ e`: `cond ∧ [i-1 < pc]` (`conj cp (i-1)`).

Las referencias a `i-1` son bits de la fila porque `oPc = 0`. -/
def pcSelGate (e cp ncp i : Nat) : Gate :=
  if i = 0 then (if e = 0 then Gate.conj cp cp else Gate.const true)
  else if i < e then Gate.disj ncp (i - 1)
  else Gate.conj cp (i - 1)

/-- Las referencias de `pcSelGate` no pasan de `max cp (max ncp i)`. -/
theorem pcSelGate_refs_le {e cp ncp i k : Nat} (hk : k ∈ (pcSelGate e cp ncp i).refs) :
    k ≤ max cp (max ncp i) := by
  unfold pcSelGate at hk
  by_cases h0 : i = 0
  · rw [ite_eq_left h0] at hk
    by_cases he0 : e = 0
    · rw [ite_eq_left he0] at hk
      simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> omega
    · rw [ite_eq_right he0] at hk
      simp [Gate.refs] at hk
  · rw [ite_eq_right h0] at hk
    by_cases hlt : i < e
    · rw [ite_eq_left hlt] at hk
      simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> omega
    · rw [ite_eq_right hlt] at hk
      simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> omega

/-- **Valor del contador condicional**: `pcSelGate` evalúa a `[i < if cond then pc+1 else e]`. -/
theorem pcSelGate_eval {L : Nat} {v : Nat → Bool} {e cp ncp pc i : Nat} {cond : Bool}
    (hbits : ∀ j, j < L + 1 → v j = decide (j < pc))
    (hcp : v cp = cond) (hncp : v ncp = !cond)
    (hi : i < L + 1) (_he : e ≤ L) :
    (pcSelGate e cp ncp i).eval v = decide (i < (if cond then pc + 1 else e)) := by
  unfold pcSelGate
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, h0]
    by_cases he0 : e = 0
    · rw [ite_eq_left he0, he0]
      cases cond with
      | true =>
          show (v cp && v cp) = decide (0 < pc + 1)
          rw [hcp]
          simp
      | false =>
          show (v cp && v cp) = decide (0 < 0)
          rw [hcp]
          simp
    · rw [ite_eq_right he0]
      cases cond with
      | true =>
          show true = decide (0 < pc + 1)
          simp
      | false =>
          show true = decide (0 < e)
          exact (decide_eq_true (Nat.pos_of_ne_zero he0)).symm
  · rw [ite_eq_right h0]
    have hb : v (i - 1) = decide (i - 1 < pc) := hbits (i - 1) (by omega)
    have hstep : decide (i - 1 < pc) = decide (i < pc + 1) := decide_congr (by omega)
    by_cases hlt : i < e
    · rw [ite_eq_left hlt]
      cases cond with
      | true =>
          show (v ncp || v (i - 1)) = decide (i < pc + 1)
          rw [hncp, hb, hstep]
          simp
      | false =>
          show (v ncp || v (i - 1)) = decide (i < e)
          rw [hncp, hb, decide_eq_true hlt]
          simp
    · rw [ite_eq_right hlt]
      cases cond with
      | true =>
          show (v cp && v (i - 1)) = decide (i < pc + 1)
          rw [hcp, hb, hstep]
          simp
      | false =>
          show (v cp && v (i - 1)) = decide (i < e)
          rw [hcp, hb, decide_eq_false hlt]
          simp

/-! ## 3. La rama `br` -/

/-- Bloque de la rama `br c e` con la condición en la variable `p1` y su negación en `p2`:
una puerta auxiliar `Gate.neg cp` (cuya variable queda en `B = x.length + gs.length`) y una
puerta por bit de la fila. -/
def brBlockList (L D e p1 p2 cp : Nat) : List Gate :=
  [Gate.neg cp] ++ asgGateList (cfgLen L D)
    (fun i => if i < L + 1 then pcSelGate e p1 p2 i else Gate.conj i i)

theorem brBlockList_length (L D e p1 p2 cp : Nat) :
    (brBlockList L D e p1 p2 cp).length = cfgLen L D + 1 := by
  simp [brBlockList, asgGateList_length]

/-- **Núcleo de la rama `br`**: con la condición en la variable `p1` y su negación en `p2`,
el bloque calcula bit a bit `encCfg (stepI (Instr.br c e) (decCfg x))`. -/
theorem branch_br_core (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) (c : Cond) (e : Nat) (he : e ≤ L)
    (cp p1 p2 : Nat) (hcp : cp < x.length + gs.length)
    (hp1 : p1 ≤ x.length + gs.length) (hp2 : p2 ≤ x.length + gs.length)
    (hv1 : (vars x (gs ++ [Gate.neg cp])).getD p1 false
      = Cond.eval c (decCfg L D x).st)
    (hv2 : (vars x (gs ++ [Gate.neg cp])).getD p2 false
      = !(Cond.eval c (decCfg L D x).st)) :
    GateSpec x (gs ++ brBlockList L D e p1 p2 cp)
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ brBlockList L D e p1 p2 cp)).getD
            (x.length + gs.length + 1 + i) false
          = encBit L D (stepI (Instr.br c e) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  let c0 : Cfg := stepI (Instr.br c e) (decCfg L D x)
  have hpc0 : c0.pc
      = (if Cond.eval c (decCfg L D x).st then (decCfg L D x).pc + 1 else e) := rfl
  have hcs0 : c0.cs = (decCfg L D x).cs := rfl
  have hst0 : c0.st = (decCfg L D x).st := rfl
  have hgs1 : GateSpec x (gs ++ [Gate.neg cp]) := gateSpec_neg hgs hcp
  have hBl : x.length + (gs ++ [Gate.neg cp]).length = x.length + gs.length + 1 := by
    rw [List.length_append, List.length_singleton]; omega
  have hfit : ∀ i, i < cfgLen L D →
      ∀ k, k ∈ (if i < L + 1 then pcSelGate e p1 p2 i else Gate.conj i i).refs →
        k < x.length + (gs ++ [Gate.neg cp]).length := by
    intro i hi k hk
    rw [hBl]
    by_cases h1 : i < L + 1
    · rw [ite_eq_left h1] at hk
      have hle := pcSelGate_refs_le hk
      omega
    · rw [ite_eq_right h1] at hk
      simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> omega
  obtain ⟨hspec, hval⟩ := asgGateList_spec x (gs ++ [Gate.neg cp]) hgs1 (cfgLen L D)
    (fun i => if i < L + 1 then pcSelGate e p1 p2 i else Gate.conj i i) hfit
  have hblock : gs ++ brBlockList L D e p1 p2 cp
      = (gs ++ [Gate.neg cp]) ++ asgGateList (cfgLen L D)
          (fun i => if i < L + 1 then pcSelGate e p1 p2 i else Gate.conj i i) := by
    rw [brBlockList, List.append_assoc]
  rw [hblock]
  refine ⟨hspec, fun i hi => ?_⟩
  have hpos : x.length + gs.length + 1 + i
      = x.length + (gs ++ [Gate.neg cp]).length + i := by omega
  rw [hpos, hval i hi]
  have hval0 : ∀ k, k < x.length → (vars x (gs ++ [Gate.neg cp])).getD k false
      = x.getD k false := fun k hk => vars_stable x (gs ++ [Gate.neg cp]) k hk
  have hL1 : oCsN L D = L + 1 := rfl
  by_cases h1 : i < L + 1
  · rw [ite_eq_left h1]
    have hbitsv : ∀ j, j < L + 1 →
        (vars x (gs ++ [Gate.neg cp])).getD j false = decide (j < (decCfg L D x).pc) := by
      intro j hj
      rw [hval0 j (by omega), rowGetD hrow j, encCfg_pc (c := decCfg L D x) hj]
    rw [pcSelGate_eval (L := L) (e := e) (pc := (decCfg L D x).pc)
      (cond := Cond.eval c (decCfg L D x).st) hbitsv hv1 hv2 h1 he,
      ← encCfg_getD (c := c0) hi, encCfg_pc (c := c0) h1, hpc0]
  · rw [ite_eq_right h1]
    show ((vars x (gs ++ [Gate.neg cp])).getD i false
        && (vars x (gs ++ [Gate.neg cp])).getD i false) = encBit L D c0 i
    rw [Bool.and_self, hval0 i (by omega), rowGetD hrow i, ← encCfg_getD (c := c0) hi]
    by_cases h2 : i < oFl L D
    · exact encCfg_stable_mid (c := decCfg L D x) (c' := c0) hcs0.symm
        (by rw [hst0]) (by rw [hst0]) (by omega) h2
    · by_cases h3 : i < oInp L D
      · rw [encCfg_flag_bit (c := decCfg L D x) (by omega) h3,
          encCfg_flag_bit (c := c0) (by omega) h3, hst0]
      · exact encCfg_stable_tape (c := decCfg L D x) (c' := c0) (by rw [hst0])
          (by rw [hst0]) (by rw [hst0]) (by omega) hi

/-- **Rama `br` (polaridad positiva)**: la condición es el bit `cp` de la fila. -/
theorem branch_br_pos (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) (c : Cond) (e : Nat) (he : e ≤ L)
    (cp : Nat) (hcp : cp < x.length + gs.length)
    (hcond : Cond.eval c (decCfg L D x).st = (vars x gs).getD cp false) :
    GateSpec x (gs ++ brBlockList L D e cp (x.length + gs.length) cp)
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ brBlockList L D e cp (x.length + gs.length) cp)).getD
            (x.length + gs.length + 1 + i) false
          = encBit L D (stepI (Instr.br c e) (decCfg L D x)) i := by
  have hvcp : (vars x (gs ++ [Gate.neg cp])).getD cp false
      = (vars x gs).getD cp false :=
    getD_vars_append_blk x gs [Gate.neg cp] (by rw [vars_length]; exact hcp)
  have hvneg : (vars x (gs ++ [Gate.neg cp])).getD (x.length + gs.length) false
      = !((vars x gs).getD cp false) := by
    rw [getD_vars_append_single_new x gs (Gate.neg cp)]
    rfl
  exact branch_br_core x gs hgs L D hrow c e he cp cp (x.length + gs.length) hcp
    (Nat.le_of_lt hcp) (Nat.le_refl _) (by rw [hvcp]; exact hcond.symm)
    (by rw [hvneg]; rw [hcond])

/-- **Rama `br` (polaridad negativa)**: la condición es la negación del bit `cp` de la fila. -/
theorem branch_br_neg (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) (c : Cond) (e : Nat) (he : e ≤ L)
    (cp : Nat) (hcp : cp < x.length + gs.length)
    (hcond : Cond.eval c (decCfg L D x).st = !((vars x gs).getD cp false)) :
    GateSpec x (gs ++ brBlockList L D e (x.length + gs.length) cp cp)
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ brBlockList L D e (x.length + gs.length) cp cp)).getD
            (x.length + gs.length + 1 + i) false
          = encBit L D (stepI (Instr.br c e) (decCfg L D x)) i := by
  have hvcp : (vars x (gs ++ [Gate.neg cp])).getD cp false
      = (vars x gs).getD cp false :=
    getD_vars_append_blk x gs [Gate.neg cp] (by rw [vars_length]; exact hcp)
  have hvneg : (vars x (gs ++ [Gate.neg cp])).getD (x.length + gs.length) false
      = !((vars x gs).getD cp false) := by
    rw [getD_vars_append_single_new x gs (Gate.neg cp)]
    rfl
  exact branch_br_core x gs hgs L D hrow c e he cp (x.length + gs.length) cp hcp
    (Nat.le_refl _) (Nat.le_of_lt hcp) (by rw [hvneg]; exact hcond.symm)
    (by rw [hvcp]; rw [hcond]; simp)

/-! ## 4. Los cinco condensados de un bit -/

/-- Bloque de un `br` con condensado de polaridad `b`: `b = true` usa la condición
positiva (bit `cp`), `b = false` su negación. -/
def brCondBlock (L D e cp B : Nat) : Bool → List Gate
  | true => brBlockList L D e cp B cp
  | false => brBlockList L D e B cp cp

/-- **Rama `br (outIs b) e`**. -/
theorem branch_br_outIs (b : Bool) (x : Word) (gs : List Gate) (hgs : GateSpec x gs)
    (L D : Nat) (hrow : rowOK L D x = true) (e : Nat) (he : e ≤ L) :
    GateSpec x (gs ++ brCondBlock L D e (oFl L D) (x.length + gs.length) b)
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ brCondBlock L D e (oFl L D) (x.length + gs.length) b)).getD
            (x.length + gs.length + 1 + i) false
          = encBit L D (stepI (Instr.br (Cond.outIs b) e) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  have hbit : (vars x gs).getD (oFl L D) false = (decCfg L D x).st.out := by
    rw [vars_stable x gs (oFl L D) (by omega), rowGetD hrow (oFl L D), encCfg_out]
  cases b with
  | true =>
      have hc : Cond.eval (Cond.outIs true) (decCfg L D x).st
          = (vars x gs).getD (oFl L D) false := by
        rw [hbit]; simp [Cond.eval]
      exact branch_br_pos x gs hgs L D hrow (Cond.outIs true) e he (oFl L D) (by omega) hc
  | false =>
      have hc : Cond.eval (Cond.outIs false) (decCfg L D x).st
          = !((vars x gs).getD (oFl L D) false) := by
        rw [hbit]; simp [Cond.eval]
      exact branch_br_neg x gs hgs L D hrow (Cond.outIs false) e he (oFl L D) (by omega) hc

/-- **Rama `br (flagIs b) e`**. -/
theorem branch_br_flagIs (b : Bool) (x : Word) (gs : List Gate) (hgs : GateSpec x gs)
    (L D : Nat) (hrow : rowOK L D x = true) (e : Nat) (he : e ≤ L) :
    GateSpec x (gs ++ brCondBlock L D e (oFl L D + 1) (x.length + gs.length) b)
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ brCondBlock L D e (oFl L D + 1) (x.length + gs.length) b)).getD
            (x.length + gs.length + 1 + i) false
          = encBit L D (stepI (Instr.br (Cond.flagIs b) e) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  have hbit : (vars x gs).getD (oFl L D + 1) false = (decCfg L D x).st.flag := by
    rw [vars_stable x gs (oFl L D + 1) (by omega), rowGetD hrow (oFl L D + 1), encCfg_flag]
  cases b with
  | true =>
      have hc : Cond.eval (Cond.flagIs true) (decCfg L D x).st
          = (vars x gs).getD (oFl L D + 1) false := by
        rw [hbit]; simp [Cond.eval]
      exact branch_br_pos x gs hgs L D hrow (Cond.flagIs true) e he (oFl L D + 1) (by omega) hc
  | false =>
      have hc : Cond.eval (Cond.flagIs false) (decCfg L D x).st
          = !((vars x gs).getD (oFl L D + 1) false) := by
        rw [hbit]; simp [Cond.eval]
      exact branch_br_neg x gs hgs L D hrow (Cond.flagIs false) e he (oFl L D + 1) (by omega) hc

/-- **Rama `br (accIs b) e`**. -/
theorem branch_br_accIs (b : Bool) (x : Word) (gs : List Gate) (hgs : GateSpec x gs)
    (L D : Nat) (hrow : rowOK L D x = true) (e : Nat) (he : e ≤ L) :
    GateSpec x (gs ++ brCondBlock L D e (oFl L D + 2) (x.length + gs.length) b)
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ brCondBlock L D e (oFl L D + 2) (x.length + gs.length) b)).getD
            (x.length + gs.length + 1 + i) false
          = encBit L D (stepI (Instr.br (Cond.accIs b) e) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  have hbit : (vars x gs).getD (oFl L D + 2) false = (decCfg L D x).st.acc := by
    rw [vars_stable x gs (oFl L D + 2) (by omega), rowGetD hrow (oFl L D + 2), encCfg_acc]
  cases b with
  | true =>
      have hc : Cond.eval (Cond.accIs true) (decCfg L D x).st
          = (vars x gs).getD (oFl L D + 2) false := by
        rw [hbit]; simp [Cond.eval]
      exact branch_br_pos x gs hgs L D hrow (Cond.accIs true) e he (oFl L D + 2) (by omega) hc
  | false =>
      have hc : Cond.eval (Cond.accIs false) (decCfg L D x).st
          = !((vars x gs).getD (oFl L D + 2) false) := by
        rw [hbit]; simp [Cond.eval]
      exact branch_br_neg x gs hgs L D hrow (Cond.accIs false) e he (oFl L D + 2) (by omega) hc

/-- **Rama `br auxEmpty e`**: `|aux| = 0` es `¬ bit_0` del campo de longitud de `aux`
(el unario da `bit_0 = [0 < |aux|]`). -/
theorem branch_br_auxEmpty (x : Word) (gs : List Gate) (hgs : GateSpec x gs)
    (L D : Nat) (hrow : rowOK L D x = true) (e : Nat) (he : e ≤ L) :
    GateSpec x (gs ++ brBlockList L D e (x.length + gs.length) (oAux L D) (oAux L D))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ brBlockList L D e (x.length + gs.length) (oAux L D) (oAux L D))).getD
            (x.length + gs.length + 1 + i) false
          = encBit L D (stepI (Instr.br Cond.auxEmpty e) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hbit : (vars x gs).getD (oAux L D) false
      = decide (0 < (decCfg L D x).st.aux.length) := by
    rw [vars_stable x gs (oAux L D) (by omega), rowGetD hrow (oAux L D)]
    have h := encCfg_aux_len (L := L) (D := D) (c := decCfg L D x) (i := 0) (by omega)
    rw [Nat.add_zero] at h
    exact h
  have hc : Cond.eval Cond.auxEmpty (decCfg L D x).st
      = !((vars x gs).getD (oAux L D) false) := by
    rw [hbit]
    show (decCfg L D x).st.aux.isEmpty = !decide (0 < (decCfg L D x).st.aux.length)
    cases h : (decCfg L D x).st.aux with
    | nil => rfl
    | cons a t => simp
  exact branch_br_neg x gs hgs L D hrow Cond.auxEmpty e he (oAux L D) (by omega) hc

/-- **Rama `br (readLt i) e`**: `read < i` es `¬ bit_{i-1}` del campo de `read` (para
`1 ≤ i ≤ L+1`), porque `bit_j = [j < read]`. -/
theorem branch_br_readLt (x : Word) (gs : List Gate) (hgs : GateSpec x gs)
    (L D : Nat) (hrow : rowOK L D x = true) (e : Nat) (he : e ≤ L) (i : Nat)
    (hi1 : 1 ≤ i) (hi2 : i ≤ L + 1) :
    GateSpec x (gs ++ brBlockList L D e (x.length + gs.length) (oRd L D + (i - 1))
        (oRd L D + (i - 1)))
    ∧ ∀ j, (hj : j < cfgLen L D) →
        (vars x (gs ++ brBlockList L D e (x.length + gs.length) (oRd L D + (i - 1))
            (oRd L D + (i - 1)))).getD
            (x.length + gs.length + 1 + j) false
          = encBit L D (stepI (Instr.br (Cond.readLt i) e) (decCfg L D x)) j := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hbit : (vars x gs).getD (oRd L D + (i - 1)) false
      = decide (i - 1 < (decCfg L D x).st.read) := by
    rw [vars_stable x gs (oRd L D + (i - 1)) (by omega), rowGetD hrow (oRd L D + (i - 1)),
      encCfg_rd (c := decCfg L D x) (i := i - 1) (by omega)]
  have hc : Cond.eval (Cond.readLt i) (decCfg L D x).st
      = !((vars x gs).getD (oRd L D + (i - 1)) false) := by
    rw [hbit]
    show decide ((decCfg L D x).st.read < i)
        = !decide (i - 1 < (decCfg L D x).st.read)
    by_cases h : i - 1 < (decCfg L D x).st.read
    · rw [decide_eq_true h,
        decide_eq_false (by omega : ¬ ((decCfg L D x).st.read < i))]
      rfl
    · rw [decide_eq_false h,
        decide_eq_true (by omega : (decCfg L D x).st.read < i)]
      rfl
  exact branch_br_neg x gs hgs L D hrow (Cond.readLt i) e he (oRd L D + (i - 1))
    (by omega) hc

/-! ## 5. No vacuidad: instancias sobre la fila de juguete -/

/-- **Instancia de `branch_br_outIs true`**: en la fila de juguete (`L = 2`, `D = 1`)
`out = true` y `pc = 1`, así que la bifurcación toma la rama «then» y el contador pasa a
`2`: su primer bit unario (posición `oPc = 0`) vale `true`. -/
example : (vars (encCfg 2 1 exCfg)
      (([] : List Gate) ++ brCondBlock 2 1 0 (oFl 2 1)
        ((encCfg 2 1 exCfg).length + ([] : List Gate).length) true)).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + 1 + 0) false = true := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_br_outIs true (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 hrow 0
    (by decide)).2 0 (by decide : (0 : Nat) < cfgLen 2 1)
  rw [h, ← encCfg_getD (c := stepI (Instr.br (Cond.outIs true) 0)
      (decCfg 2 1 (encCfg 2 1 exCfg))) (by decide : (0 : Nat) < cfgLen 2 1),
    encCfg_pc (c := stepI (Instr.br (Cond.outIs true) 0) (decCfg 2 1 (encCfg 2 1 exCfg)))
      (i := 0) (by decide : (0 : Nat) < 2 + 1),
    decCfg_enc exCfg_wf]
  rfl

/-- **Instancia de `branch_br_accIs false`**: `acc = true`, así que `accIs false` es falso
y la bifurcación salta a `e = 0`: el contador siguiente es `0` y su primer bit es `false`. -/
example : (vars (encCfg 2 1 exCfg)
      (([] : List Gate) ++ brCondBlock 2 1 0 (oFl 2 1 + 2)
        ((encCfg 2 1 exCfg).length + ([] : List Gate).length) false)).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + 1 + 0) false = false := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_br_accIs false (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 hrow 0
    (by decide)).2 0 (by decide : (0 : Nat) < cfgLen 2 1)
  rw [h, ← encCfg_getD (c := stepI (Instr.br (Cond.accIs false) 0)
      (decCfg 2 1 (encCfg 2 1 exCfg))) (by decide : (0 : Nat) < cfgLen 2 1),
    encCfg_pc (c := stepI (Instr.br (Cond.accIs false) 0) (decCfg 2 1 (encCfg 2 1 exCfg)))
      (i := 0) (by decide : (0 : Nat) < 2 + 1),
    decCfg_enc exCfg_wf]
  rfl

/-- **Instancia de `branch_br_readLt 2`**: `read = 1 < 2`, así que la condición es cierta y
el contador pasa a `pc + 1 = 2`: su primer bit unario es `true`. -/
example : (vars (encCfg 2 1 exCfg)
      (([] : List Gate) ++ brBlockList 2 1 0
        ((encCfg 2 1 exCfg).length + ([] : List Gate).length) (oRd 2 1 + 1)
        (oRd 2 1 + 1))).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + 1 + 0) false = true := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_br_readLt (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 hrow 0
    (by decide : (0 : Nat) ≤ 2) 2 (by decide) (by decide)).2 0
    (by decide : (0 : Nat) < cfgLen 2 1)
  rw [h, ← encCfg_getD (c := stepI (Instr.br (Cond.readLt 2) 0)
      (decCfg 2 1 (encCfg 2 1 exCfg))) (by decide : (0 : Nat) < cfgLen 2 1),
    encCfg_pc (c := stepI (Instr.br (Cond.readLt 2) 0) (decCfg 2 1 (encCfg 2 1 exCfg)))
      (i := 0) (by decide : (0 : Nat) < 2 + 1),
    decCfg_enc exCfg_wf]
  rfl

end Riveros.Cx
