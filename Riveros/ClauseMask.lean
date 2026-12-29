import Riveros.SATEquation

/-!
# P1.8 / P1.9 — Forma cerrada de la máscara de cláusula, patrón y subcubo

Fuente: O. Riveros, *A Generalization of the SAT Equation Theorem to Arbitrary CNF
Formulas via Bitwise OR Encoding*, §2–§3 (Def. 2.2–2.4 y la fórmula de `S_C`), y
*Conexiones SAT–COVERTRACE* (Def. 2.2, Thm 4.1(a)).

Convenciones (`i` indexada desde 0): `r_i(C)` es el bit que hace falso el literal
(`+i ↦ 0`, `−i ↦ 1`), `B(C) = Σ_{i : C i ≠ none} r_i(C)·2^{n-1-i}` es la contribución base
y las variables ausentes `M_C` tienen peso `w_i = 2^{n-1-i}`.

Prop. 2.4 / §3: la máscara de la cláusula es

  `S_C = 2^{B(C)} · Π_{i ∈ M_C} (1 + 2^{w_i})`

y aquí se prueba que ese producto coincide con `mask n (clauseFalse C)`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Bits requeridos, patrón y subcubo `Q(p(C))` -/

/-- Bit que hace falso un literal: `+i` es falso si `x_i = 0`, `−i` si `x_i = 1`. -/
def reqBit : Sign → Bool
  | .pos => false
  | .neg => true

theorem litFalse_eq_true_iff (s : Sign) (v : Bool) :
    litFalse s v = true ↔ v = reqBit s := by
  cases s <;> cases v <;> simp [litFalse, reqBit]

/-- Patrón de la cláusula `C` (Def. 2.2–2.3): el bit requerido si la variable está
presente, `none` si está ausente (variable libre). -/
def clausePattern {n : Nat} (C : Clause n) : Fin n → Option Bool :=
  fun i => (C i).map reqBit

/-- **Subcubo** `Q(p(C))`: exactamente las asignaciones que falsifican la cláusula
(Def. 2.2 de Conexiones; Thm 4.1(a)). -/
theorem clauseFalse_iff_cube {n : Nat} (C : Clause n) (a : Assignment n) :
    clauseFalse C a = true ↔
      ∀ i : Fin n, ∀ b : Bool, clausePattern C i = some b → a i = b := by
  rw [clauseFalse_eq_true]
  constructor
  · intro h i b hb
    cases hC : C i with
    | none => simp [clausePattern, hC] at hb
    | some s =>
        simp only [clausePattern, hC, Option.map_some, Option.some.injEq] at hb
        subst hb
        exact (litFalse_eq_true_iff s (a i)).mp (h i s hC)
  · intro h i s hC
    exact (litFalse_eq_true_iff s (a i)).mpr
      (h i (reqBit s) (by simp [clausePattern, hC]))

/-! ## Contribución base `B(C)` y forma cerrada de la máscara -/

/-- Valor numérico de un bit (`true` ↦ 1). -/
def bitVal (b : Bool) : Nat := if b then 1 else 0

/-- Contribución base `B(C)` (Def. 2.4): los bits requeridos en su posición. -/
def clauseBase : (n : Nat) → Clause n → Nat
  | 0, _ => 0
  | n + 1, C => (match C 0 with
      | none => 0
      | some s => bitVal (reqBit s) * 2 ^ n) + clauseBase n (fun i => C i.succ)

/-- Pesos `2^{n-1-i}` de las variables ausentes `M_C`. -/
def absentWeights : (n : Nat) → Clause n → List Nat
  | 0, _ => []
  | n + 1, C =>
      (match C 0 with | none => [2 ^ n] | some _ => []) ++ absentWeights n (fun i => C i.succ)

/-- **Forma cerrada de la máscara de cláusula** (Prop. 2.4 / §3):

  `clauseMask n C = 2^{B(C)} · Π_{e ∈ M_C} (1 + 2^{e})`. -/
def clauseMask (n : Nat) (C : Clause n) : Nat :=
  2 ^ (clauseBase n C) * ((absentWeights n C).map (fun e => 1 + 2 ^ e)).prod

/-! ## Lemas sobre `powSum`, `pos` y bloques -/

theorem powSum_append (l₁ l₂ : List Nat) :
    powSum (l₁ ++ l₂) = powSum l₁ + powSum l₂ := by
  simp [powSum, List.map_append, List.sum_append]

/-- Desplazar todos los exponentes en `K` multiplica la suma por `2^K`. -/
theorem powSum_map_add (K : Nat) (l : List Nat) :
    powSum (l.map (fun x => K + x)) = 2 ^ K * powSum l := by
  induction l with
  | nil => simp [powSum]
  | cons x t ih =>
      show powSum ((K + x) :: t.map (fun x => K + x)) = 2 ^ K * powSum (x :: t)
      rw [powSum_cons, powSum_cons, ih, Nat.pow_add, Nat.left_distrib]

/-- `pos (consAssign b a) = [b]·2^n + pos a`. -/
theorem pos_consAssign (b : Bool) {n : Nat} (a : Assignment n) :
    pos (consAssign b a) = (if b then 2 ^ n else 0) + pos a := rfl

/-- Fijar la primera variable en `b` desplaza todas las posiciones en `[b]·2^n`. -/
theorem powSum_map_consAssign (b : Bool) {n : Nat} (L : List (Assignment n)) :
    powSum (List.map (fun a => pos (consAssign b a)) L)
      = 2 ^ (if b then 2 ^ n else 0) * powSum (List.map (fun a => pos a) L) := by
  induction L with
  | nil => simp [powSum]
  | cons a t ih =>
      show powSum (pos (consAssign b a) :: List.map (fun a => pos (consAssign b a)) t)
        = 2 ^ (if b then 2 ^ n else 0) * powSum (pos a :: List.map (fun a => pos a) t)
      rw [powSum_cons, powSum_cons, ih, pos_consAssign, Nat.pow_add, Nat.left_distrib]

/-- Reasociar el `map` de un `map`. -/
theorem map_pos_consAssign (b : Bool) {n : Nat} (L : List (Assignment n)) :
    List.map (fun a => pos a) (List.map (consAssign b) L)
      = List.map (fun a => pos (consAssign b a)) L := List.map_map

/-- **Máscara por bloques**: separar la primera variable da la suma del bloque `x_0 = 0`
más el bloque `x_0 = 1` desplazado en `2^n` bits. -/
theorem mask_succ (n : Nat) (p : Assignment (n + 1) → Bool) :
    mask (n + 1) p
      = mask n (fun a => p (consAssign false a))
        + 2 ^ (2 ^ n) * mask n (fun a => p (consAssign true a)) := by
  have h1 : (allAssignments (n + 1)).filter p
      = List.map (consAssign false)
          (List.filter (fun a => p (consAssign false a)) (allAssignments n))
        ++ List.map (consAssign true)
          (List.filter (fun a => p (consAssign true a)) (allAssignments n)) := by
    show (List.filter p (((allAssignments n).map (consAssign false))
          ++ ((allAssignments n).map (consAssign true)))) = _
    rw [List.filter_append, List.filter_map, List.filter_map]
    rfl
  show powSum (List.map (fun a => pos a) ((allAssignments (n + 1)).filter p)) = _
  rw [h1, List.map_append, powSum_append]
  rw [map_pos_consAssign false, map_pos_consAssign true]
  rw [powSum_map_consAssign false, powSum_map_consAssign true]
  simp [mask]

/-! ## Descomposición de la cláusula en cabeza y cola -/

/-- Cabeza de la cláusula: valor booleano del literal de la variable `0`
(`true` si la variable está ausente, que no impone condición). -/
def clauseHead {n : Nat} (C : Clause (n + 1)) (b : Bool) : Bool :=
  match C 0 with
  | none => true
  | some s => litFalse s b

theorem clauseFalse_consAssign {n : Nat} (C : Clause (n + 1)) (b : Bool) (a : Assignment n) :
    clauseFalse C (consAssign b a) = (clauseHead C b && clauseFalse (fun i => C i.succ) a) := rfl

theorem clauseHead_none {n : Nat} {C : Clause (n + 1)} (h : C 0 = none) (b : Bool) :
    clauseHead C b = true := by
  unfold clauseHead
  rw [h]

theorem clauseHead_pos {n : Nat} {C : Clause (n + 1)} (h : C 0 = some .pos) :
    clauseHead C false = true ∧ clauseHead C true = false := by
  unfold clauseHead
  rw [h]
  exact ⟨rfl, rfl⟩

theorem clauseHead_neg {n : Nat} {C : Clause (n + 1)} (h : C 0 = some .neg) :
    clauseHead C false = false ∧ clauseHead C true = true := by
  unfold clauseHead
  rw [h]
  exact ⟨rfl, rfl⟩

/-! ## Prop. 2.4 / Thm 4.1(a): la forma cerrada es la máscara de la cláusula -/

/-- **Prop. 2.4**: `2^{B(C)}·Π_{i∈M_C}(1 + 2^{w_i}) = mask n (clauseFalse C)`. -/
theorem clauseMask_eq_mask : (n : Nat) → (C : Clause n) →
    clauseMask n C = mask n (clauseFalse C)
  | 0, C => by
      have h1 : clauseMask 0 C = 1 := rfl
      have h2 : clauseFalse C = (fun _ : Assignment 0 => true) := rfl
      rw [h1, h2]
      rfl
  | n + 1, C => by
      have ih := clauseMask_eq_mask n (fun i => C i.succ)
      show 2 ^ clauseBase (n + 1) C * ((absentWeights (n + 1) C).map (fun e => 1 + 2 ^ e)).prod
        = mask (n + 1) (clauseFalse C)
      rw [mask_succ]
      cases hC0 : C 0 with
      | none =>
          have hblk : ∀ b : Bool,
              (fun a : Assignment n => clauseFalse C (consAssign b a))
                = clauseFalse (fun i => C i.succ) := by
            intro b
            funext a
            rw [clauseFalse_consAssign, clauseHead_none hC0 b]
            rfl
          rw [hblk false, hblk true]
          have hb : clauseBase (n + 1) C = clauseBase n (fun i => C i.succ) := by
            show (match C 0 with | none => 0 | some s => bitVal (reqBit s) * 2 ^ n)
                + clauseBase n (fun i => C i.succ) = clauseBase n (fun i => C i.succ)
            rw [hC0]
            simp
          have hw : absentWeights (n + 1) C
              = [2 ^ n] ++ absentWeights n (fun i => C i.succ) := by
            show (match C 0 with | none => [2 ^ n] | some _ => [])
                ++ absentWeights n (fun i => C i.succ) = _
            rw [hC0]
          rw [hb, hw, List.map_append, List.prod_append]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
          rw [← ih, Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc,
            Nat.mul_comm (2 ^ clauseBase n (fun i => C i.succ)) (2 ^ 2 ^ n), Nat.mul_assoc]
          rfl
      | some s =>
          have hbase : clauseBase (n + 1) C
              = bitVal (reqBit s) * 2 ^ n + clauseBase n (fun i => C i.succ) := by
            show (match C 0 with | none => 0 | some t => bitVal (reqBit t) * 2 ^ n)
                + clauseBase n (fun i => C i.succ) = _
            rw [hC0]
          have hw : absentWeights (n + 1) C = absentWeights n (fun i => C i.succ) := by
            show (match C 0 with | none => [2 ^ n] | some _ => [])
                ++ absentWeights n (fun i => C i.succ) = _
            rw [hC0]
            simp
          rw [hbase, hw]
          cases s with
          | pos =>
              obtain ⟨hf, ht⟩ := clauseHead_pos hC0
              have hblk : (fun a : Assignment n => clauseFalse C (consAssign false a))
                  = clauseFalse (fun i => C i.succ) := by
                funext a
                rw [clauseFalse_consAssign, hf]
                rfl
              have hblk1 : (fun a : Assignment n => clauseFalse C (consAssign true a))
                  = (fun _ => false) := by
                funext a
                rw [clauseFalse_consAssign, ht]
                rfl
              rw [hblk, hblk1, mask_false, Nat.mul_zero, Nat.add_zero]
              have hz : bitVal (reqBit .pos) * 2 ^ n = 0 := by simp [bitVal, reqBit]
              rw [hz, Nat.zero_add, ← ih]
              rfl
          | neg =>
              obtain ⟨hf, ht⟩ := clauseHead_neg hC0
              have hblk : (fun a : Assignment n => clauseFalse C (consAssign false a))
                  = (fun _ => false) := by
                funext a
                rw [clauseFalse_consAssign, hf]
                rfl
              have hblk1 : (fun a : Assignment n => clauseFalse C (consAssign true a))
                  = clauseFalse (fun i => C i.succ) := by
                funext a
                rw [clauseFalse_consAssign, ht]
                rfl
              rw [hblk, hblk1, mask_false, Nat.zero_add]
              have ho : bitVal (reqBit .neg) * 2 ^ n = 2 ^ n := by simp [bitVal, reqBit]
              rw [ho, Nat.pow_add, ← ih, Nat.mul_assoc]
              rfl

/-! ## P1.9 — Región prohibida `U(F)` y `#SAT = 2^n − |U(F)|` -/

/-- Región prohibida `U(F)` (Def. 2.2 de Conexiones): las asignaciones que falsifican `F`. -/
def forbidden {n : Nat} (F : CNF n) (a : Assignment n) : Bool := falsifies F a

/-- `|U(F)|` es el peso de Hamming de la máscara. -/
theorem card_forbidden {n : Nat} (F : CNF n) :
    satCount n (forbidden F) = popcnt (mask n (falsifies F)) :=
  (popcnt_mask n (falsifies F)).symm

/-- **Thm 4.1(b) de Conexiones**: `#SAT(F) = 2^n − |U(F)|`. -/
theorem sat_eq_sub_card {n : Nat} (F : CNF n) :
    satCount n (fun a => !falsifies F a) = 2 ^ n - satCount n (forbidden F) := by
  rw [card_forbidden]
  exact satCount_eq_sub F

/-! ## P1.9 — Coherencia de `pos` con la suma ponderada `Σ_i [a i]·2^{n-1-i}` -/

/-- Suma sobre `Fin n` (recursiva, sin Mathlib). -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun i => f i.succ)

/-- Congruencia de `finSum` en la función sumando. -/
theorem finSum_congr : (n : Nat) → (f g : Fin n → Nat) → (∀ i, f i = g i) →
    finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      show f 0 + finSum n (fun i => f i.succ) = g 0 + finSum n (fun i => g i.succ)
      rw [h 0, finSum_congr n _ _ (fun i => h i.succ)]

/-- **Def. 2.1, coherencia**: la posición binaria recursiva (bit más significativo primero)
es la suma ponderada `pos a = Σ_i [a i]·2^{n-1-i}`. -/
theorem pos_eq_sum : (n : Nat) → (a : Assignment n) →
    pos a = finSum n (fun i => (if a i then 1 else 0) * 2 ^ (n - (i.val + 1)))
  | 0, _ => rfl
  | n + 1, a => by
      have ih := pos_eq_sum n (fun i => a i.succ)
      show (if a 0 then 2 ^ n else 0) + pos (fun i => a i.succ)
        = (if a 0 then 1 else 0) * 2 ^ (n + 1 - (0 + 1))
          + finSum n (fun i => (if a i.succ then 1 else 0) * 2 ^ (n + 1 - ((i.succ).val + 1)))
      rw [ih]
      have h0 : (if a 0 then 1 else 0) * 2 ^ (n + 1 - (0 + 1))
          = (if a 0 then 2 ^ n else 0) := by
        cases a 0 <;> simp
      have htail : finSum n (fun i => (if a i.succ then 1 else 0)
            * 2 ^ (n + 1 - ((i.succ).val + 1)))
          = finSum n (fun i => (if a i.succ then 1 else 0) * 2 ^ (n - (i.val + 1))) := by
        apply finSum_congr
        intro i
        have hexp : n + 1 - ((i.succ).val + 1) = n - (i.val + 1) := by
          have hlt : i.val < n := i.isLt
          show n + 1 - (i.val + 1 + 1) = n - (i.val + 1)
          omega
        rw [hexp]
      rw [h0, htail]

/-! ## Comprobaciones por evaluación (ejemplos §6 del artículo) -/

/-- §6.1: `C1 = (x1 ∨ x2 ∨ ¬x3)`: `B = 1`, `M_C = ∅`, `S_C = 2`. -/
example : clauseMask 3 (mk3 (some .pos) (some .pos) (some .neg)) = 2 := by decide

/-- §6.1: `C2 = (¬x1 ∨ x2 ∨ x3)`: `B = 4`, `M_C = ∅`, `S_C = 16`. -/
example : clauseMask 3 (mk3 (some .neg) (some .pos) (some .pos)) = 16 := by decide

/-- §6.2: `C = (x1 ∨ ¬x2)` con `x3` ausente: `B = 2`, `w_3 = 1`,
`S_C = 2^2·(1 + 2^1) = 12`. -/
example : clauseMask 3 (mk3 (some .pos) (some .neg) none) = 12 := by decide

/-- §6.3: las dos máscaras se combinan por OR: `12 ||| 16 = 28`. -/
example : clauseMask 3 (mk3 (some .pos) (some .neg) none)
    ||| clauseMask 3 (mk3 (some .neg) (some .pos) (some .pos)) = 28 := by decide

end Riveros.SAT
