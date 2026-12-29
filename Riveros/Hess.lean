import Riveros.Walsh

/-!
# P9.1 — Identidad de Fourier de una cláusula (HESS §2: `prop:parity`, `cor:weighted`, `lem:clause`)

Fuente: O. Riveros, *HESS*, §2 (`sec:fourier`, `prop:parity`, `cor:weighted`,
`lem:clause`, `thm:identity`).

Para una cláusula `C` de ancho `w` y una asignación `x`, sea `y` el vector de valores de
verdad de los `w` literales de `C` (`litTrue C x`). Con `E(C)` la familia de ecuaciones
`e_{C,S}` indexada por los subconjuntos no vacíos `S` de los literales de `C`:

  `Σ_{S ≠ ∅} ω_w · [⊕_{i∈S} y_i = 1] = 2^{K−1} · [C satisfecha]`,   `ω_w = 2^{K−w}`.

Codificación: un subconjunto de los literales de `C` es una asignación `α : Assignment n`
que se anula fuera del soporte de `C`; `subSum` suma sobre esos `α` por recursión (cada
subconjunto aparece exactamente una vez, incluido el vacío). La proposición de paridad
subyacente es

  `Σ_{α ⊆ supp C} [α·y = 1] = 2^{w−1} · [y ≠ 0]`.

Contenido:

- `litCount`, `litTrue`, `subSupport`, `subSum`.
- `subSum_congr/add/neg/const`.
- **`subSum_parity`** (`prop:parity`, forma con soporte): `Σ_{α ⊆ supp C} [α·y = 1] =
  2^{litCount C − 1}` si `y ≠ 0`, y `0` si no.
- **`clause_identity`** (`cor:weighted` + `lem:clause`): la suma ponderada vale
  `2^{K−1}` si `C` se satisface y `0` si no.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Ancho, vector de verdad y subconjuntos del soporte -/

/-- Ancho de la cláusula: número de literales presentes. -/
def litCount : (n : Nat) → Clause n → Nat
  | 0, _ => 0
  | n + 1, C =>
      (match C 0 with | none => 0 | some _ => 1) + litCount n (fun i => C i.succ)

/-- Vector de valores de verdad de los literales de `C` en `x` (`false` en las variables
ausentes). -/
def litTrue {n : Nat} (C : Clause n) (x : Assignment n) : Assignment n :=
  fun i => match C i with
    | none => false
    | some s => !litFalse s (x i)

/-- `α` es un subconjunto del soporte de `C`: sólo vale `true` donde `C` tiene literal. -/
def subSupport {n : Nat} (C : Clause n) (α : Assignment n) : Bool :=
  allFin n (fun i => match C i with
    | none => !α i
    | some _ => true)

/-- Suma sobre los subconjuntos del soporte de `C`: `subSum n C f = Σ_{α ⊆ supp C} f α`. -/
def subSum : (n : Nat) → (C : Clause n) → (Assignment n → Int) → Int
  | 0, _, f => f (fun i => i.elim0)
  | n + 1, C, f =>
      match C 0 with
      | none => subSum n (fun i => C i.succ) (fun α' => f (consAssign false α'))
      | some _ =>
          subSum n (fun i => C i.succ) (fun α' => f (consAssign false α'))
            + subSum n (fun i => C i.succ) (fun α' => f (consAssign true α'))

/-! ## Propiedades de `subSupport` y `litTrue` -/

theorem subSupport_eq_true {n : Nat} (C : Clause n) (α : Assignment n) :
    subSupport C α = true ↔ ∀ i : Fin n, C i = none → α i = false := by
  rw [subSupport, allFin_eq_true]
  constructor
  · intro h i hi
    have hi' := h i
    rw [hi] at hi'
    cases hα : α i <;> simp_all
  · intro h i
    cases hC : C i with
    | none =>
        have := h i hC
        rw [this]
        rfl
    | some s => rfl

theorem subSupport_consAssign_false {n : Nat} {C : Clause (n + 1)} (h : C 0 = none)
    (α' : Assignment n) :
    subSupport C (consAssign false α') = subSupport (fun i => C i.succ) α' := by
  simp only [subSupport, allFin, h]
  rfl

theorem subSupport_consAssign {n : Nat} {C : Clause (n + 1)} (h : C 0 ≠ none) (b : Bool)
    (α' : Assignment n) :
    subSupport C (consAssign b α') = subSupport (fun i => C i.succ) α' := by
  cases hC : C 0 with
  | none => exact absurd hC h
  | some s =>
      simp only [subSupport, allFin, hC]
      rfl

theorem isZeroA_litTrue {n : Nat} (C : Clause n) (x : Assignment n) :
    isZeroA (litTrue C x) = clauseFalse C x := by
  rw [isZeroA, clauseFalse]
  congr 1
  funext i
  cases hC : C i with
  | none => simp [litTrue, hC]
  | some s => simp [litTrue, hC]

theorem litTrue_consAssign {n : Nat} (C : Clause (n + 1)) (b : Bool) (x : Assignment n) :
    litTrue C (consAssign b x)
      = consAssign (match C 0 with | none => false | some s => !litFalse s b)
          (litTrue (fun i => C i.succ) x) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem litCount_zero_iff : (n : Nat) → (C : Clause n) →
    (litCount n C = 0 ↔ ∀ i : Fin n, C i = none)
  | 0, C => by
      constructor
      · intro _ i; exact i.elim0
      · intro _; rfl
  | n + 1, C => by
      constructor
      · intro h i
        cases hC : C 0 with
        | none =>
            have htail := litCount_zero_iff n (fun j => C j.succ)
            have h2 : litCount n (fun j => C j.succ) = 0 := by
              rw [show litCount (n + 1) C = (match C 0 with | none => 0 | some _ => 1)
                + litCount n (fun j => C j.succ) from rfl, hC] at h
              omega
            cases i using Fin.cases with
            | zero => exact hC
            | succ j => exact htail.mp h2 j
        | some s =>
            exfalso
            have h1 : litCount (n + 1) C = 1 + litCount n (fun j => C j.succ) := by
              show (match C 0 with | none => 0 | some _ => 1)
                + litCount n (fun j => C j.succ) = 1 + litCount n (fun j => C j.succ)
              rw [hC]
            omega
      · intro h
        cases hC : C 0 with
        | none =>
            have htail := (litCount_zero_iff n (fun j => C j.succ)).mpr
              (fun j => h j.succ)
            show (match C 0 with | none => 0 | some _ => 1)
              + litCount n (fun j => C j.succ) = 0
            rw [hC]
            rw [htail]
        | some s => exact absurd (h 0) (by rw [hC]; simp)

theorem subSupport_isZeroA {n : Nat} {C : Clause n} {y : Assignment n}
    (hy : subSupport C y = true) (h0 : litCount n C = 0) : isZeroA y = true := by
  have hall := (litCount_zero_iff n C).mp h0
  rw [isZeroA, allFin_eq_true]
  intro i
  have h := (subSupport_eq_true C y).mp hy i (hall i)
  show !y i = true
  rw [h]
  rfl

/-! ## Linealidad de `subSum` -/

theorem subSum_congr : (n : Nat) → (C : Clause n) → {f g : Assignment n → Int} →
    (∀ α, f α = g α) → subSum n C f = subSum n C g
  | 0, _, f, g, h => h _
  | n + 1, C, f, g, h => by
      cases hC : C 0 with
      | none =>
          simp only [subSum, hC]
          exact subSum_congr n _ (fun α' => h (consAssign false α'))
      | some s =>
          simp only [subSum, hC]
          rw [subSum_congr n _ (f := fun α' => f (consAssign false α'))
                (g := fun α' => g (consAssign false α')) (fun α' => h _)]
          rw [subSum_congr n _ (f := fun α' => f (consAssign true α'))
                (g := fun α' => g (consAssign true α')) (fun α' => h _)]

theorem subSum_add : (n : Nat) → (C : Clause n) → (f g : Assignment n → Int) →
    subSum n C (fun α => f α + g α) = subSum n C f + subSum n C g
  | 0, _, f, g => rfl
  | n + 1, C, f, g => by
      cases hC : C 0 with
      | none =>
          simp only [subSum, hC]
          exact subSum_add n _ _ _
      | some s =>
          simp only [subSum, hC]
          rw [subSum_add n _ (fun α' => f (consAssign false α'))
                (fun α' => g (consAssign false α')),
            subSum_add n _ (fun α' => f (consAssign true α'))
                (fun α' => g (consAssign true α'))]
          omega

theorem subSum_neg : (n : Nat) → (C : Clause n) → (f : Assignment n → Int) →
    subSum n C (fun α => - f α) = - subSum n C f
  | 0, _, f => rfl
  | n + 1, C, f => by
      cases hC : C 0 with
      | none =>
          simp only [subSum, hC]
          exact subSum_neg n _ _
      | some s =>
          simp only [subSum, hC]
          rw [subSum_neg n _ (fun α' => f (consAssign false α')),
            subSum_neg n _ (fun α' => f (consAssign true α'))]
          omega

/-- Número de subconjuntos del soporte: `Σ_{α ⊆ supp C} 1 = 2^{litCount C}`. -/
theorem subSum_const : (n : Nat) → (C : Clause n) → (c : Int) →
    subSum n C (fun _ => c) = (2 : Int) ^ litCount n C * c
  | 0, C, c => by
      show c = (2 : Int) ^ (0 : Nat) * c
      simp
  | n + 1, C, c => by
      cases hC : C 0 with
      | none =>
          simp only [subSum, hC]
          rw [subSum_const n (fun i => C i.succ) c]
          have hcount : litCount (n + 1) C = litCount n (fun i => C i.succ) := by
            simp [litCount, hC]
          rw [hcount]
      | some s =>
          simp only [subSum, hC]
          rw [subSum_const n (fun i => C i.succ) c]
          have hcount : litCount (n + 1) C = 1 + litCount n (fun i => C i.succ) := by
            simp [litCount, hC]
          rw [hcount, Nat.add_comm 1 (litCount n (fun i => C i.succ)), Int.pow_succ]
          have h2 : (2 : Int) ^ litCount n (fun i => C i.succ) * 2
              = 2 ^ litCount n (fun i => C i.succ) + 2 ^ litCount n (fun i => C i.succ) := by
            rw [Int.mul_comm, Int.two_mul]
          rw [h2, Int.add_mul]

theorem litCount_pos_of_not_isZeroA {n : Nat} {C : Clause n} {y : Assignment n}
    (hy : subSupport C y = true) (h0 : isZeroA y = false) : 1 ≤ litCount n C := by
  apply Classical.byContradiction
  intro hlt
  have hzero : litCount n C = 0 := by omega
  have h1 := subSupport_isZeroA hy hzero
  rw [h0] at h1
  exact Bool.noConfusion h1

theorem dot_consAssign (a b : Bool) {n : Nat} (β x : Assignment n) :
    dot (n + 1) (consAssign a β) (consAssign b x) = ((a && b) ^^ dot n β x) := rfl

theorem dot_consAssign_left (a : Bool) {n : Nat} (α' : Assignment n) (y : Assignment (n + 1)) :
    dot (n + 1) (consAssign a α') y = ((a && y 0) ^^ dot n α' (fun i => y i.succ)) := rfl

theorem consAssign_eq_of_zero {n : Nat} {y : Assignment (n + 1)} (h0 : y 0 = false) :
    consAssign false (fun i => y i.succ) = y := by
  rw [← h0]
  exact consAssign_eta y

theorem isZeroA_eq_tail {n : Nat} {y : Assignment (n + 1)} (h0 : y 0 = false) :
    isZeroA y = isZeroA (fun i => y i.succ) := by
  have h := consAssign_eq_of_zero (n := n) h0
  rw [← h, isZeroA_consAssign]
  rfl

/-! ## `prop:parity`: la proposición de paridad -/

/-- **Proposición de paridad** (HESS, `prop:parity`), forma con soporte:

  `Σ_{α ⊆ supp C} [α·y = 1] = 2^{litCount C − 1}` si `y ≠ 0`, y `0` si `y = 0`.

Los subconjuntos `S ≠ ∅` de los literales de `C` están en biyección con las asignaciones
`α` soportadas en `C`; el subconjunto vacío (`α = 0`) contribuye `0`. -/
theorem subSum_parity : (n : Nat) → (C : Clause n) → (y : Assignment n) →
    subSupport C y = true →
    subSum n C (fun α => if dot n α y then (1 : Int) else 0)
      = if isZeroA y then 0 else (2 : Int) ^ (litCount n C - 1)
  | 0, C, y, hy => by
      have hz : isZeroA y = true := by
        show allFin 0 (fun i => !y i) = true
        rfl
      rw [if_pos hz]
      show (if dot 0 (fun i => i.elim0) y then (1 : Int) else 0) = 0
      rfl
  | n + 1, C, y, hy => by
      cases hC : C 0 with
      | none =>
          have hy0 : y 0 = false := (subSupport_eq_true C y).mp hy 0 hC
          have hsup' : subSupport (fun i => C i.succ) (fun i => y i.succ) = true := by
            rw [← subSupport_consAssign_false (C := C) hC (fun i => y i.succ),
              consAssign_eq_of_zero hy0]
            exact hy
          simp only [subSum, hC]
          have hf : (fun α' : Assignment n =>
                (if dot (n + 1) (consAssign false α') y then (1 : Int) else 0))
              = fun α' => if dot n α' (fun i => y i.succ) then 1 else 0 := by
            funext α'
            rw [dot_consAssign_left]
            simp
          rw [hf, subSum_parity n (fun i => C i.succ) (fun i => y i.succ) hsup',
            isZeroA_eq_tail hy0]
          have hcount : litCount (n + 1) C = litCount n (fun i => C i.succ) := by
            simp [litCount, hC]
          rw [hcount]
      | some s =>
          have hne : C 0 ≠ none := by rw [hC]; simp
          have hsup' : subSupport (fun i => C i.succ) (fun i => y i.succ) = true := by
            rw [← subSupport_consAssign (C := C) hne (y 0) (fun i => y i.succ),
              consAssign_eta y]
            exact hy
          have hcount : litCount (n + 1) C = litCount n (fun i => C i.succ) + 1 := by
            have h1 : litCount (n + 1) C = 1 + litCount n (fun i => C i.succ) := by
              simp [litCount, hC]
            omega
          simp only [subSum, hC]
          have hP0 : subSum n (fun i => C i.succ)
                (fun α' => (if dot (n + 1) (consAssign false α') y then (1 : Int) else 0))
              = if isZeroA (fun i => y i.succ) then 0
                else (2 : Int) ^ (litCount n (fun i => C i.succ) - 1) := by
            have hf : (fun α' : Assignment n =>
                  (if dot (n + 1) (consAssign false α') y then (1 : Int) else 0))
                = fun α' => if dot n α' (fun i => y i.succ) then 1 else 0 := by
              funext α'
              rw [dot_consAssign_left]
              simp
            rw [hf]
            exact subSum_parity n (fun i => C i.succ) (fun i => y i.succ) hsup'
          have hP1 : subSum n (fun i => C i.succ)
                (fun α' => (if dot (n + 1) (consAssign true α') y then (1 : Int) else 0))
              = subSum n (fun i => C i.succ)
                (fun α' => if ((y 0) ^^ dot n α' (fun i => y i.succ)) then (1 : Int) else 0) := by
            apply subSum_congr
            intro α'
            rw [dot_consAssign_left]
            simp
          rw [hP0, hP1]
          by_cases hy0 : y 0 = true
          · have hz : isZeroA y = false := by
              rw [← consAssign_eta y, hy0, isZeroA_consAssign]
              rfl
            have hzn : ¬ (isZeroA y = true) := by rw [hz]; intro h; exact Bool.noConfusion h
            rw [if_neg hzn]
            have hP1b : subSum n (fun i => C i.succ)
                  (fun α' => if ((y 0) ^^ dot n α' (fun i => y i.succ)) then (1 : Int) else 0)
                = subSum n (fun i => C i.succ)
                  (fun α' => (1 : Int) - (if dot n α' (fun i => y i.succ) then 1 else 0)) := by
              apply subSum_congr
              intro α'
              rw [hy0]
              cases dot n α' (fun i => y i.succ) <;> decide
            rw [hP1b]
            have hlin : subSum n (fun i => C i.succ)
                  (fun α' => (1 : Int) - (if dot n α' (fun i => y i.succ) then 1 else 0))
                = subSum n (fun i => C i.succ) (fun _ => (1 : Int))
                  - subSum n (fun i => C i.succ)
                      (fun α' => if dot n α' (fun i => y i.succ) then 1 else 0) := by
              have hsplit : (fun α' : Assignment n =>
                    (1 : Int) - (if dot n α' (fun i => y i.succ) then 1 else 0))
                  = fun α' => (fun _ => (1 : Int)) α'
                      + (fun α'' => - (if dot n α'' (fun i => y i.succ) then 1 else 0)) α' := by
                funext α'
                simp only []
                by_cases hd : dot n α' (fun i => y i.succ) <;> simp [hd]
              rw [hsplit, subSum_add, subSum_neg, Int.sub_eq_add_neg]
            have hP0' : subSum n (fun i => C i.succ)
                  (fun α' => if dot n α' (fun i => y i.succ) then (1 : Int) else 0)
                = if isZeroA (fun i => y i.succ) then 0
                  else (2 : Int) ^ (litCount n (fun i => C i.succ) - 1) :=
              subSum_parity n (fun i => C i.succ) (fun i => y i.succ) hsup'
            rw [hlin, subSum_const, Int.mul_one, hP0', hcount, Nat.add_sub_cancel]
            omega
          · have hy0' : y 0 = false := by
              cases h : y 0 <;> simp_all
            rw [isZeroA_eq_tail hy0']
            have hP1c : subSum n (fun i => C i.succ)
                  (fun α' => if ((y 0) ^^ dot n α' (fun i => y i.succ)) then (1 : Int) else 0)
                = if isZeroA (fun i => y i.succ) then 0
                  else (2 : Int) ^ (litCount n (fun i => C i.succ) - 1) := by
              have hfun : (fun α' : Assignment n =>
                    if ((y 0) ^^ dot n α' (fun i => y i.succ)) then (1 : Int) else 0)
                  = fun α' => if dot n α' (fun i => y i.succ) then 1 else 0 := by
                funext α'
                rw [hy0']
                simp
              rw [hfun]
              exact subSum_parity n (fun i => C i.succ) (fun i => y i.succ) hsup'
            rw [hP1c]
            by_cases hzy : isZeroA (fun i => y i.succ) = true
            · rw [if_pos hzy, if_pos hzy]
              omega
            · rw [if_neg hzy, if_neg hzy]
              have hpos : 1 ≤ litCount n (fun i => C i.succ) :=
                litCount_pos_of_not_isZeroA hsup' (by simpa using hzy)
              have hpow : (2 : Int) ^ litCount n (fun i => C i.succ)
                  = 2 ^ (litCount n (fun i => C i.succ) - 1)
                    + 2 ^ (litCount n (fun i => C i.succ) - 1) := by
                have h1 : litCount n (fun i => C i.succ) - 1 + 1
                    = litCount n (fun i => C i.succ) := by omega
                calc (2 : Int) ^ litCount n (fun i => C i.succ)
                    = 2 ^ (litCount n (fun i => C i.succ) - 1 + 1) := by rw [h1]
                  _ = 2 ^ (litCount n (fun i => C i.succ) - 1) * 2 := Int.pow_succ _ _
                  _ = 2 ^ (litCount n (fun i => C i.succ) - 1)
                        + 2 ^ (litCount n (fun i => C i.succ) - 1) := by
                      rw [Int.mul_comm, Int.two_mul]
              rw [hcount, Nat.add_sub_cancel, ← hpow]

theorem subSupport_litTrue {n : Nat} (C : Clause n) (x : Assignment n) :
    subSupport C (litTrue C x) = true := by
  rw [subSupport_eq_true]
  intro i hi
  show litTrue C x i = false
  simp [litTrue, hi]

/-- **`cor:weighted` + `lem:clause`**: la contribución lineal ponderada de una cláusula
de ancho `w = litCount C ≤ K` vale

  `Σ_{S ≠ ∅} ω_w · [⊕_{i∈S} y_i = 1] = 2^{K−1}` si `C` se satisface en `x`, y `0` si no. -/
theorem clause_identity {n : Nat} (C : Clause n) (x : Assignment n) {K : Nat}
    (hK : litCount n C ≤ K) :
    (2 : Int) ^ (K - litCount n C) *
        subSum n C (fun α => if dot n α (litTrue C x) then (1 : Int) else 0)
      = (2 : Int) ^ (K - 1) * (if clauseFalse C x then 0 else 1) := by
  rw [subSum_parity n C (litTrue C x) (subSupport_litTrue C x)]
  have hz : isZeroA (litTrue C x) = clauseFalse C x := isZeroA_litTrue C x
  by_cases hcf : clauseFalse C x = true
  · rw [hz, if_pos hcf, if_pos hcf]
    exact Int.mul_zero _
  · have hcf' : clauseFalse C x = false := by
      cases h : clauseFalse C x <;> simp_all
    rw [hz, if_neg (by simp [hcf']), if_neg (by simp [hcf'])]
    have hpos : 1 ≤ litCount n C :=
      litCount_pos_of_not_isZeroA (subSupport_litTrue C x) (by rw [hz]; exact hcf')
    have hexp : K - litCount n C + (litCount n C - 1) = K - 1 := by omega
    rw [← Int.pow_add, hexp, Int.mul_one]

/-! ## `thm:identity`: identidad global para una CNF -/

/-- Número de cláusulas satisfechas por `x` (`sat_φ(x)`), como entero. -/
def satNum {n : Nat} (F : CNF n) (x : Assignment n) : Int :=
  ((F.filter (fun C => !clauseFalse C x)).length : Int)

/-- Puntuación lineal de HESS: suma de las contribuciones ponderadas de las cláusulas. -/
def hessScore {n : Nat} (K : Nat) (F : CNF n) (x : Assignment n) : Int :=
  (F.map (fun C =>
    (2 : Int) ^ (K - litCount n C) *
      subSum n C (fun α => if dot n α (litTrue C x) then (1 : Int) else 0))).sum

theorem satNum_cons {n : Nat} (C : Clause n) (T : CNF n) (x : Assignment n) :
    satNum (C :: T) x = (if clauseFalse C x then 0 else 1) + satNum T x := by
  show (((C :: T).filter (fun D => !clauseFalse D x)).length : Int)
      = (if clauseFalse C x then 0 else 1) + ((T.filter (fun D => !clauseFalse D x)).length : Int)
  cases hc : clauseFalse C x with
  | true =>
      have h : List.filter (fun D => !clauseFalse D x) (C :: T)
          = List.filter (fun D => !clauseFalse D x) T :=
        List.filter_cons_of_neg (by simp [hc])
      rw [h]
      simp
  | false =>
      have h : List.filter (fun D => !clauseFalse D x) (C :: T)
          = C :: List.filter (fun D => !clauseFalse D x) T :=
        List.filter_cons_of_pos (by simp [hc])
      rw [h, List.length_cons]
      simp
      omega

theorem satNum_nil {n : Nat} (x : Assignment n) : satNum ([] : CNF n) x = 0 := rfl

/-- **`thm:identity` (HESS, Teorema global)**: para una CNF de ancho máximo `K`,

  `score_{E(φ)}(x) = 2^{K−1} · sat_φ(x)`. -/
theorem hess_identity : (K : Nat) → (n : Nat) → (F : CNF n) →
    (∀ C ∈ F, litCount n C ≤ K) → (x : Assignment n) →
    hessScore K F x = (2 : Int) ^ (K - 1) * satNum F x
  | K, n, [], _, x => by
      show (0 : Int) = (2 : Int) ^ (K - 1) * 0
      rw [Int.mul_zero]
  | K, n, C :: T, hF, x => by
      have hC : litCount n C ≤ K := hF C (List.mem_cons_self)
      have hT : ∀ D ∈ T, litCount n D ≤ K :=
        fun D hD => hF D (List.mem_cons_of_mem _ hD)
      have hterm := clause_identity C x hC
      show (2 : Int) ^ (K - litCount n C) *
            subSum n C (fun α => if dot n α (litTrue C x) then (1 : Int) else 0)
          + hessScore K T x
        = (2 : Int) ^ (K - 1) * satNum (C :: T) x
      rw [hterm, hess_identity K n T hT x, satNum_cons]
      rw [Int.mul_add]

/-! ## `prop:size`: tamaño de la linealización -/

/-- Número de ecuaciones de la linealización: `|E(φ)| = Σ_C (2^{|C|} − 1)`. -/
def eqCount {n : Nat} (F : CNF n) : Nat :=
  (F.map (fun C => 2 ^ litCount n C - 1)).sum

/-- Ocurrencias (literales) en las ecuaciones: `Σ_C |C|(2^{|C|} − 1)`. -/
def occCount {n : Nat} (F : CNF n) : Nat :=
  (F.map (fun C => litCount n C * (2 ^ litCount n C - 1))).sum

theorem eqCount_cons {n : Nat} (C : Clause n) (T : CNF n) :
    eqCount (C :: T) = (2 ^ litCount n C - 1) + eqCount T := by
  simp [eqCount]

theorem eqCount_nil {n : Nat} : eqCount ([] : CNF n) = 0 := rfl

/-- **`prop:size`**: con ancho máximo 3, `|E(φ)| ≤ 7m`. -/
theorem eqCount_le_seven : (n : Nat) → (F : CNF n) →
    (∀ C ∈ F, litCount n C ≤ 3) → eqCount F ≤ 7 * F.length
  | n, [], _ => by simp [eqCount]
  | n, C :: T, h => by
      have hC : litCount n C ≤ 3 := h C List.mem_cons_self
      have hT : ∀ D ∈ T, litCount n D ≤ 3 := fun D hD => h D (List.mem_cons_of_mem _ hD)
      have ih := eqCount_le_seven n T hT
      rw [eqCount_cons]
      have h1 : 2 ^ litCount n C - 1 ≤ 7 := by
        have h2 : 2 ^ litCount n C ≤ 8 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hC
          simpa using this
        omega
      have hlen : (C :: T).length = T.length + 1 := rfl
      rw [hlen]
      omega

/-- **`prop:size`** (ocurrencias): con ancho máximo 3, a lo sumo `21m` ocurrencias. -/
theorem occCount_le : (n : Nat) → (F : CNF n) →
    (∀ C ∈ F, litCount n C ≤ 3) → occCount F ≤ 21 * F.length
  | n, [], _ => by simp [occCount]
  | n, C :: T, h => by
      have hC : litCount n C ≤ 3 := h C List.mem_cons_self
      have hT : ∀ D ∈ T, litCount n D ≤ 3 := fun D hD => h D (List.mem_cons_of_mem _ hD)
      have ih := occCount_le n T hT
      show litCount n C * (2 ^ litCount n C - 1) + occCount T ≤ 21 * (T.length + 1)
      have h1 : litCount n C * (2 ^ litCount n C - 1) ≤ 21 := by
        have h2 : 2 ^ litCount n C ≤ 8 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hC
          simpa using this
        have h3 : 2 ^ litCount n C - 1 ≤ 7 := by omega
        have := Nat.mul_le_mul hC h3
        simpa using this
      omega

/-! ## P9.2: umbral exacto y equivalencia de objetivos (`thm:baseline`, `cor:objective`) -/

/-- Peso total de la linealización: `W = Σ_C (2^{|C|} − 1)·2^{K−|C|}`. -/
def hessW {n : Nat} (K : Nat) (F : CNF n) : Int :=
  (F.map (fun C => ((2 : Int) ^ litCount n C - 1) * (2 : Int) ^ (K - litCount n C))).sum

/-- Umbral de satisfacción: `B = W − 2^{K−1}·m`, el mínimo peso insatisfecho. -/
def hessB {n : Nat} (K : Nat) (F : CNF n) : Int :=
  hessW K F - (2 : Int) ^ (K - 1) * (F.length : Int)

/-- Energía lineal de HESS: `U(x) = W − score(x)`. -/
def hessU {n : Nat} (K : Nat) (F : CNF n) (x : Assignment n) : Int :=
  hessW K F - hessScore K F x

theorem pow_half_pos (K : Nat) : (0 : Int) < (2 : Int) ^ (K - 1) :=
  Int.pow_pos (by decide)

theorem satNum_le_length (n : Nat) (F : CNF n) (x : Assignment n) :
    satNum F x ≤ (F.length : Int) := by
  unfold satNum
  have h := List.length_filter_le (fun C : Clause n => !clauseFalse C x) F
  omega

/-- **`thm:baseline` (forma `U`)**: `U(x) = B + 2^{K−1}·(m − sat_φ(x))`. -/
theorem hessU_eq (n : Nat) (K : Nat) (F : CNF n) (hK : ∀ C ∈ F, litCount n C ≤ K)
    (x : Assignment n) :
    hessU K F x
      = hessB K F + (2 : Int) ^ (K - 1) * ((F.length : Int) - satNum F x) := by
  unfold hessU hessB
  rw [hess_identity K n F hK x, Int.mul_sub]
  omega

/-- `U(x) ≥ B` para toda asignación (el umbral es el mínimo). -/
theorem hessU_ge_B (n : Nat) (K : Nat) (F : CNF n) (hK : ∀ C ∈ F, litCount n C ≤ K)
    (x : Assignment n) : hessB K F ≤ hessU K F x := by
  rw [hessU_eq n K F hK x]
  have hc : (0 : Int) ≤ (2 : Int) ^ (K - 1) := Int.le_of_lt (pow_half_pos K)
  have hle : (0 : Int) ≤ (F.length : Int) - satNum F x := by
    have := satNum_le_length n F x
    omega
  have := Int.mul_nonneg hc hle
  omega

/-- **`thm:baseline`**: `U(x) = B` si y sólo si `sat_φ(x) = m`. -/
theorem hessU_eq_B_iff (n : Nat) (K : Nat) (F : CNF n)
    (hK : ∀ C ∈ F, litCount n C ≤ K) (x : Assignment n) :
    hessU K F x = hessB K F ↔ satNum F x = (F.length : Int) := by
  rw [hessU_eq n K F hK x]
  have hc : (0 : Int) < (2 : Int) ^ (K - 1) := pow_half_pos K
  constructor
  · intro h
    have h1 : (2 : Int) ^ (K - 1) * ((F.length : Int) - satNum F x) = 0 := by omega
    rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · omega
    · omega
  · intro h
    rw [h]
    rw [Int.sub_self, Int.mul_zero, Int.add_zero]

theorem length_filter_eq_length_iff {α : Type} (p : α → Bool) :
    (l : List α) → (l.filter p).length = l.length ↔ ∀ x ∈ l, p x = true
  | [] => by simp
  | x :: t => by
      cases hx : p x with
      | true =>
          have h1 : List.filter p (x :: t) = x :: List.filter p t :=
            List.filter_cons_of_pos (by simp [hx])
          rw [h1, List.length_cons, List.length_cons, Nat.add_right_cancel_iff,
            length_filter_eq_length_iff p t]
          constructor
          · intro h y hy
            rw [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact hx
            · exact h y hy
          · intro h y hy
            exact h y (List.mem_cons_of_mem _ hy)
      | false =>
          have h1 : List.filter p (x :: t) = List.filter p t :=
            List.filter_cons_of_neg (by simp [hx])
          constructor
          · intro h
            rw [h1] at h
            have hle := List.length_filter_le p t
            have hlen : (x :: t).length = t.length + 1 := rfl
            omega
          · intro h
            exact absurd hx (by simpa using h x List.mem_cons_self)

theorem falsifies_eq_false_iff (n : Nat) (F : CNF n) (x : Assignment n) :
    falsifies F x = false ↔ ∀ C ∈ F, clauseFalse C x = false := by
  rw [falsifies, List.any_eq_false]
  constructor
  · intro h C hC
    cases hc : clauseFalse C x with
    | false => rfl
    | true => exact absurd hc (h C hC)
  · intro h C hC
    rw [h C hC]
    intro hh
    exact Bool.noConfusion hh

/-- `sat_φ(x) = m` si y sólo si `x` satisface toda cláusula. -/
theorem satNum_eq_length_iff (n : Nat) (F : CNF n) (x : Assignment n) :
    satNum F x = (F.length : Int) ↔ falsifies F x = false := by
  rw [falsifies_eq_false_iff]
  unfold satNum
  constructor
  · intro h C hC
    have h1 := (length_filter_eq_length_iff (fun D : Clause n => !clauseFalse D x) F).mp
      (by omega)
    have h2 := h1 C hC
    cases hc : clauseFalse C x <;> simp_all
  · intro h
    have h1 := (length_filter_eq_length_iff
      (fun D : Clause n => !clauseFalse D x) F).mpr (fun D hD => by
        rw [h D hD]; rfl)
    rw [h1]

/-- **`thm:baseline`, corolario**: `U(x) = B` si y sólo si `x` satisface `φ`. -/
theorem hessU_eq_B_iff_models (n : Nat) (K : Nat) (F : CNF n)
    (hK : ∀ C ∈ F, litCount n C ≤ K) (x : Assignment n) :
    hessU K F x = hessB K F ↔ falsifies F x = false := by
  rw [hessU_eq_B_iff n K F hK x, satNum_eq_length_iff n F x]

/-- `φ` es satisfacible si y sólo si existe `x` con `U(x) = B`. -/
theorem satisfiable_iff_exists_U_eq_B (n : Nat) (K : Nat) (F : CNF n)
    (hK : ∀ C ∈ F, litCount n C ≤ K) :
    (∃ x : Assignment n, falsifies F x = false)
      ↔ (∃ x : Assignment n, hessU K F x = hessB K F) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (hessU_eq_B_iff_models n K F hK x).mpr hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (hessU_eq_B_iff_models n K F hK x).mp hx⟩

/-- **`cor:objective`** (objetivos `sat` y `score`): `sat` y `score` tienen el mismo orden. -/
theorem cor_objective_score (n : Nat) (K : Nat) (F : CNF n)
    (hK : ∀ C ∈ F, litCount n C ≤ K) (x y : Assignment n) :
    satNum F x > satNum F y ↔ hessScore K F x > hessScore K F y := by
  rw [hess_identity K n F hK x, hess_identity K n F hK y]
  have hc : (0 : Int) < (2 : Int) ^ (K - 1) := pow_half_pos K
  constructor
  · intro h
    exact Int.mul_lt_mul_of_pos_left h hc
  · intro h
    rcases Int.lt_trichotomy (satNum F x) (satNum F y) with h1 | h1 | h1
    · exfalso
      have := Int.mul_lt_mul_of_pos_left h1 hc
      omega
    · rw [h1] at h
      exact absurd h (Int.lt_irrefl _)
    · exact h1

/-- **`cor:objective`** (objetivos `sat` y `U`): `sat` y `U` tienen órdenes opuestos. -/
theorem cor_objective_U (n : Nat) (K : Nat) (F : CNF n)
    (hK : ∀ C ∈ F, litCount n C ≤ K) (x y : Assignment n) :
    satNum F x > satNum F y ↔ hessU K F x < hessU K F y := by
  rw [hessU_eq n K F hK x, hessU_eq n K F hK y]
  have hc : (0 : Int) < (2 : Int) ^ (K - 1) := pow_half_pos K
  constructor
  · intro h
    have h1 : (F.length : Int) - satNum F x < (F.length : Int) - satNum F y := by omega
    have h2 := Int.mul_lt_mul_of_pos_left h1 hc
    omega
  · intro h
    rcases Int.lt_trichotomy (satNum F x) (satNum F y) with h1 | h1 | h1
    · exfalso
      have h2 : (F.length : Int) - satNum F y < (F.length : Int) - satNum F x := by omega
      have h3 := Int.mul_lt_mul_of_pos_left h2 hc
      omega
    · rw [h1] at h
      exact absurd h (Int.lt_irrefl _)
    · exact h1

end Riveros.SAT
