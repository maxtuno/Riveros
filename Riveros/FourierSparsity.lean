import Riveros.Hess

/-!
# P4.1(c) — Dispersión de Fourier de una DSOP

Fuente: O. Riveros, *Complejidad de representaciones de la Ecuación SAT*, Prop. 3.1(c) y
Teo. 3.3 (cláusula ancha):

> si un DSOP tiene cubos con soportes `P_1, …, P_K`, entonces
>   `s(F) ≤ Σ_{j=1}^{K} 2^{|P_j|}`.

Aquí `s(F)` es el número de coeficientes de Walsh–Hadamard no nulos del indicador de la
función representada.  El soporte de un patrón `p` es `P = {i : p i ≠ none}` y su
cardinal es `fixedCount n p` (`= n − freeCount n p`, el ancho `k(p)`).

Contenido:

- `fixedCount` (`k(p)`) y `freeCount_add_fixedCount`: `freeCount + fixedCount = n`.
- `suppIn p α`: `α` vale `false` en las coordenadas libres de `p`.
- **`walsh_cubeInd_eq`**: espectro exacto de un cubo.
- `walsh_cubeInd_ne_zero_iff`: coeficiente no nulo **sii** `α` soportada en `p`.
- **`fourierSparsity_cubeInd`**: un cubo con `k` coordenadas fijadas tiene exactamente
  `2^k` coeficientes no nulos.
- **`fourierSparsity_le_of_disjFam`** (Prop. 3.1(c)).
- **`fourierSparsity_isDsop`**, **`fourierSparsity_trace_le`** y
  **`fourierSparsity_clauseInd`** (Teo. 3.3).

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Ancho del patrón: coordenadas fijadas -/

/-- Número de coordenadas fijadas por un patrón (`k(p) = n − freeCount p`). -/
def fixedCount : (n : Nat) → (Fin n → Option Bool) → Nat
  | 0, _ => 0
  | n + 1, p => (if p 0 = none then 0 else 1) + fixedCount n (fun i => p i.succ)

/-- `freeCount p + fixedCount p = n` (libres + fijadas = total). -/
theorem freeCount_add_fixedCount : (n : Nat) → (p : Pat n) →
    freeCount n p + fixedCount n p = n
  | 0, p => rfl
  | n + 1, p => by
      have ih := freeCount_add_fixedCount n (fun i => p i.succ)
      have h1 : (if p 0 = none then 1 else 0) + (if p 0 = none then 0 else 1) = 1 := by
        by_cases h : p 0 = none <;> simp [h]
      show (if p 0 = none then 1 else 0) + freeCount n (fun i => p i.succ)
          + ((if p 0 = none then 0 else 1) + fixedCount n (fun i => p i.succ)) = n + 1
      omega

/-! ## Soporte de una asignación respecto de un patrón -/

/-- `α` está soportada en el soporte de `p`: vale `false` en las coordenadas libres
de `p`. -/
def suppIn {n : Nat} (p : Pat n) (α : Assignment n) : Bool :=
  allFin n (fun i => match p i with
    | none => !α i
    | some _ => true)

theorem suppIn_eq_true {n : Nat} (p : Pat n) (α : Assignment n) :
    suppIn p α = true ↔ ∀ i, p i = none → α i = false := by
  rw [suppIn, allFin_eq_true]
  constructor
  · intro h i hi
    have h2 := h i
    rw [hi] at h2
    cases hα : α i <;> simp_all
  · intro h i
    cases hp : p i with
    | none =>
        have h' := h i hp
        rw [h']
        rfl
    | some b => rfl

/-- Descomposición de `suppIn` por la primera coordenada. -/
theorem suppIn_succ {n : Nat} (p : Pat (n + 1)) (α : Assignment (n + 1)) :
    suppIn p α
      = ((match p 0 with
            | none => !α 0
            | some _ => true)
          && suppIn (fun i => p i.succ) (fun i => α i.succ)) := rfl

/-- `fill` también se descompone por la primera coordenada. -/
theorem fill_consAssign {n : Nat} (p : Pat (n + 1)) :
    fill p
      = consAssign (match p 0 with
          | some b => b
          | none => false)
          (fill (fun i => p i.succ)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-! ## El carácter factoriza por la primera coordenada -/

theorem sign_consAssign_mul {n : Nat} (α : Assignment (n + 1)) (b : Bool)
    (a : Assignment n) :
    sign α (consAssign b a)
      = (if (α 0 && b) = true then (-1 : Int) else 1) * sign (fun i => α i.succ) a := by
  rw [sign, sign]
  have hdot : dot (n + 1) α (consAssign b a)
      = ((α 0 && b) ^^ dot n (fun i => α i.succ) a) := rfl
  rw [hdot]
  cases (α 0 && b) <;> cases dot n (fun i => α i.succ) a <;> rfl

/-! ## Espectro exacto de un cubo -/

/-- Contribución de la primera coordenada `b` a la transformada del cubo `p`. -/
theorem walsh_cubeInd_cons (n : Nat) (p : Pat (n + 1)) (α : Assignment (n + 1))
    (b : Bool) :
    sumAll n (fun a => sign α (consAssign b a) * cubeInd p (consAssign b a))
      = (if (α 0 && b) = true then (-1 : Int) else 1)
        * (if patHeadOK p b then
            walsh n (cubeInd (fun i => p i.succ)) (fun i => α i.succ)
          else 0) := by
  have hinc : ∀ a : Assignment n,
      inCube p (consAssign b a) = (patHeadOK p b && inCube (fun i => p i.succ) a) :=
    fun a => bool_eq_of_iff (by rw [Bool.and_eq_true]; exact inCube_consAssign_iff p b a)
  have hfun : (fun a : Assignment n => sign α (consAssign b a) * cubeInd p (consAssign b a))
      = fun a => (if (α 0 && b) = true then (-1 : Int) else 1)
          * (if patHeadOK p b then
              sign (fun i => α i.succ) a * cubeInd (fun i => p i.succ) a
            else 0) := by
    funext a
    rw [sign_consAssign_mul α b a]
    have hcube : cubeInd p (consAssign b a)
        = if patHeadOK p b then cubeInd (fun i => p i.succ) a else 0 := by
      rw [cubeInd, hinc a, cubeInd]
      cases patHeadOK p b <;> cases inCube (fun i => p i.succ) a <;> rfl
    rw [hcube]
    by_cases hh : patHeadOK p b = true
    · rw [if_pos hh, if_pos hh]
      exact Int.mul_assoc _ _ _
    · rw [if_neg hh, if_neg hh]
      simp only [Int.mul_zero]
  rw [hfun, sumAll_mul_left]
  congr 1
  by_cases hh : patHeadOK p b = true
  · rw [if_pos hh]
    have hH : (fun a : Assignment n =>
          if patHeadOK p b then
            sign (fun i => α i.succ) a * cubeInd (fun i => p i.succ) a
          else 0)
        = fun a => sign (fun i => α i.succ) a * cubeInd (fun i => p i.succ) a := by
      funext a
      rw [if_pos hh]
    rw [hH]
    rfl
  · rw [if_neg hh]
    have hH : (fun a : Assignment n =>
          if patHeadOK p b then
            sign (fun i => α i.succ) a * cubeInd (fun i => p i.succ) a
          else 0)
        = fun _ => (0 : Int) := by
      funext a
      rw [if_neg hh]
    rw [hH, sumAll_zero]

/-- `2^{1+f} = 2 · 2^f` en `ℤ`. -/
theorem two_pow_one_add (f : Nat) : (2 : Int) ^ (1 + f) = 2 * (2 : Int) ^ f := by
  rw [Nat.add_comm, Int.pow_succ, Int.mul_comm]

/-- **P4.1(c), espectro exacto de un cubo**: el coeficiente de Walsh de `1_{Q(p)}` en `α`
es `±2^{freeCount p}` si `α` está soportada en el soporte de `p`, y `0` si no. -/
theorem walsh_cubeInd_eq : (n : Nat) → (p : Pat n) → (α : Assignment n) →
    walsh n (cubeInd p) α
      = if suppIn p α then sign α (fill p) * (2 : Int) ^ freeCount n p else 0
  | 0, p, α => by
      have hsupp : suppIn p α = true :=
        (suppIn_eq_true p α).mpr (fun i _ => i.elim0)
      rw [if_pos hsupp]
      show sign α (fun i : Fin 0 => i.elim0) * cubeInd p (fun i : Fin 0 => i.elim0)
        = sign α (fill p) * (2 : Int) ^ 0
      rfl
  | n + 1, p, α => by
      rw [walsh, sumAll_succ, walsh_cubeInd_cons n p α false,
        walsh_cubeInd_cons n p α true]
      have hfc : freeCount (n + 1) p
          = (if p 0 = none then 1 else 0) + freeCount n (fun i => p i.succ) := rfl
      have hfill := fill_consAssign p
      have hsupp := suppIn_succ p α
      cases hp0 : p 0 with
      | none =>
          have hf0 : patHeadOK p false = true := by simp [patHeadOK, hp0]
          have hf1 : patHeadOK p true = true := by simp [patHeadOK, hp0]
          rw [hf0, hf1, hfc, if_pos hp0]
          rw [hfill, hp0, hsupp, hp0]
          cases hα0 : α 0 with
          | false =>
              simp only [hα0, Bool.false_and, Bool.false_eq_true, if_false, if_true,
                Bool.not_false, Bool.true_and]
              rw [walsh_cubeInd_eq n (fun i => p i.succ) (fun i => α i.succ)]
              rw [sign_consAssign_mul α false (fill (fun i => p i.succ))]
              simp only [hα0, Bool.false_and, Bool.false_eq_true, if_false, if_true]
              rw [two_pow_one_add]
              by_cases hs : suppIn (fun i => p i.succ) (fun i => α i.succ) = true
              · rw [if_pos hs, if_pos hs]
                simp only [Int.one_mul]
                rw [← Int.two_mul]
                ac_rfl
              · rw [if_neg hs, if_neg hs]
                simp
          | true =>
              simp only [hα0, Bool.true_and, Bool.false_eq_true, if_false, if_true,
                Bool.not_true, Bool.false_and]
              rw [walsh_cubeInd_eq n (fun i => p i.succ) (fun i => α i.succ)]
              by_cases hs : suppIn (fun i => p i.succ) (fun i => α i.succ) = true
              · rw [if_pos hs]
                simp only [Int.one_mul, Int.neg_one_mul]
                omega
              · rw [if_neg hs]
                simp
      | some c =>
          have hfc' : freeCount (n + 1) p = freeCount n (fun i => p i.succ) := by
            rw [hfc, if_neg (by simp [hp0])]; simp
          rw [hfc', hfill, hp0, hsupp, hp0]
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false, if_true,
            Bool.true_and]
          rw [walsh_cubeInd_eq n (fun i => p i.succ) (fun i => α i.succ)]
          rw [sign_consAssign_mul α c (fill (fun i => p i.succ))]
          simp only [patHeadOK, hp0]
          by_cases hs : suppIn (fun i => p i.succ) (fun i => α i.succ) = true
          · rw [if_pos hs, if_pos hs]
            cases c with
            | false => simp
            | true =>
                simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false,
                  if_true, Bool.false_beq, Bool.true_beq, Int.one_mul, Int.mul_zero,
                  Int.zero_add, Int.add_zero]
                ac_rfl
          · rw [if_neg hs, if_neg hs]
            simp

/-! ## Soporte de Fourier y su tamaño -/

/-- Predicado «el coeficiente de Walsh en `α` es no nulo». -/
def fourierSuppCoord (n : Nat) (f : Assignment n → Int) (α : Assignment n) : Bool :=
  decide (walsh n f α ≠ 0)

/-- Tamaño del soporte de Fourier de `f`: número de `α` con `f̂(α) ≠ 0`. -/
def fourierSparsity (n : Nat) (f : Assignment n → Int) : Nat :=
  ((allAssignments n).filter (fun α => fourierSuppCoord n f α)).length

/-- Un carácter nunca vale `0`. -/
theorem sign_ne_zero {n : Nat} (α x : Assignment n) : sign α x ≠ 0 := by
  rw [sign]
  cases dot n α x <;> decide

/-- El coeficiente de un cubo es no nulo sii `α` está soportada en su soporte. -/
theorem walsh_cubeInd_ne_zero_iff {n : Nat} (p : Pat n) (α : Assignment n) :
    walsh n (cubeInd p) α ≠ 0 ↔ suppIn p α = true := by
  rw [walsh_cubeInd_eq n p α]
  constructor
  · intro h
    cases hs : suppIn p α with
    | true => rfl
    | false =>
        rw [if_neg (by simp [hs])] at h
        exact absurd rfl h
  · intro h
    rw [if_pos h]
    exact Int.mul_ne_zero (sign_ne_zero α (fill p)) (Int.pow_ne_zero (by decide))

/-! ## Conteo de las `α` soportadas en un patrón -/

/-- Patrón dual: fija a `false` las coordenadas libres de `p` y libera las fijadas. -/
def dualPat {n : Nat} (p : Pat n) : Pat n :=
  fun i => match p i with
    | none => some false
    | some _ => none

theorem inCube_dualPat {n : Nat} (p : Pat n) (α : Assignment n) :
    inCube (dualPat p) α = suppIn p α := by
  apply bool_eq_of_iff
  rw [inCube_eq_true, suppIn_eq_true]
  constructor
  · intro h i hi
    exact h i false (by simp [dualPat, hi])
  · intro h i b hb
    cases hp : p i with
    | none =>
        simp [dualPat, hp] at hb
        rw [hb]
        exact h i hp
    | some c => simp [dualPat, hp] at hb

theorem freeCount_dualPat : (n : Nat) → (p : Pat n) →
    freeCount n (dualPat p) = fixedCount n p
  | 0, p => rfl
  | n + 1, p => by
      have ih := freeCount_dualPat n (fun i => p i.succ)
      have hcomp : (fun i : Fin n => dualPat p i.succ) = dualPat (fun i => p i.succ) := rfl
      show (if dualPat p 0 = none then 1 else 0)
          + freeCount n (fun i => dualPat p i.succ)
        = (if p 0 = none then 0 else 1) + fixedCount n (fun i => p i.succ)
      rw [hcomp, ih]
      cases hp : p 0 <;> simp [dualPat, hp]

/-- Número de asignaciones soportadas en el soporte de `p`: `2^{fixedCount p}`. -/
theorem satCount_suppIn {n : Nat} (p : Pat n) :
    satCount n (fun α => suppIn p α) = 2 ^ fixedCount n p := by
  have hfun : (fun α : Assignment n => suppIn p α) = inCube (dualPat p) := by
    funext α
    rw [inCube_dualPat]
  rw [hfun, satCount_inCube, freeCount_dualPat]

/-- **Teo. 3.3**: un cubo con `k` coordenadas fijadas tiene exactamente `2^k`
coeficientes de Fourier no nulos. -/
theorem fourierSparsity_cubeInd {n : Nat} (p : Pat n) :
    fourierSparsity n (cubeInd p) = 2 ^ fixedCount n p := by
  show ((allAssignments n).filter
      (fun α => decide (walsh n (cubeInd p) α ≠ 0))).length = _
  have hcongr : (fun α : Assignment n => decide (walsh n (cubeInd p) α ≠ 0))
      = fun α => suppIn p α := by
    funext α
    apply bool_eq_of_iff
    rw [decide_eq_true_iff, walsh_cubeInd_ne_zero_iff]
  rw [hcongr]
  exact satCount_suppIn p

/-! ## Linealidad y familias disjuntas -/

theorem walsh_add (n : Nat) (f g : Assignment n → Int) (α : Assignment n) :
    walsh n (fun x => f x + g x) α = walsh n f α + walsh n g α := by
  rw [walsh, walsh, walsh, ← sumAll_add]
  apply sumAll_congr
  intro x
  rw [Int.mul_add]

theorem walsh_zero (n : Nat) (α : Assignment n) :
    walsh n (fun _ => (0 : Int)) α = 0 := by
  rw [walsh]
  have h : (fun x : Assignment n => sign α x * (0 : Int)) = fun _ => 0 := by
    funext x
    exact Int.mul_zero _
  rw [h, sumAll_zero]

theorem mul_list_sum (c : Int) : (l : List Int) →
    c * l.sum = (l.map (fun a => c * a)).sum
  | [] => by simp
  | a :: t => by
      rw [List.sum_cons, Int.mul_add, List.map_cons, List.sum_cons, mul_list_sum c t]

theorem sumAll_list_sum (n : Nat) : (L : List (Assignment n → Int)) →
    sumAll n (fun x => (L.map (fun g => g x)).sum) = (L.map (fun g => sumAll n g)).sum
  | [] => by
      have h : (fun x : Assignment n => (([] : List (Assignment n → Int)).map
            (fun g => g x)).sum) = fun _ => (0 : Int) := by
        funext x
        rfl
      rw [h, sumAll_zero]
      rfl
  | g :: t => by
      have ih := sumAll_list_sum n t
      have hfun : (fun x : Assignment n => ((g :: t).map (fun h => h x)).sum)
          = fun x => g x + (t.map (fun h => h x)).sum := by
        funext x
        rw [List.map_cons, List.sum_cons]
      rw [hfun, sumAll_add, ih, List.map_cons, List.sum_cons]

/-- Linealidad de la transformada sobre una suma finita de funciones. -/
theorem walsh_list_sum (n : Nat) (L : List (Assignment n → Int)) (α : Assignment n) :
    walsh n (fun x => (L.map (fun g => g x)).sum) α
      = (L.map (fun g => walsh n g α)).sum := by
  rw [walsh]
  have hfun : (fun x : Assignment n => sign α x * (L.map (fun g => g x)).sum)
      = fun x => ((L.map (fun g => fun y => sign α y * g y)).map (fun h => h x)).sum := by
    funext x
    have h1 : (L.map (fun g => fun y => sign α y * g y)).map (fun h => h x)
        = (L.map (fun g => g x)).map (fun a => sign α x * a) := by
      rw [List.map_map, List.map_map]
      rfl
    rw [h1, ← mul_list_sum]
  rw [hfun, sumAll_list_sum, List.map_map]
  rfl

/-- Para una familia disjunta, el indicador de la unión es la suma de los indicadores
de los cubos: `Σ_{p ∈ U} 1_{Q(p)} = [Cov(U)]`. -/
theorem cubeInd_sum_eq_cov : (n : Nat) → (U : List (Pat n)) → disjFam n U →
    (α : Assignment n) →
    (U.map (fun p => cubeInd p α)).sum = if cov n U α then 1 else 0
  | n, [], _, α => by
      show ([] : List Int).sum = if cov n [] α then (1 : Int) else 0
      rw [cov_nil]
      rfl
  | n, p :: U, h, α => by
      have hU := disjFam_cons_tail h
      rw [List.map_cons, List.sum_cons, cubeInd_sum_eq_cov n U hU α, cov_cons]
      cases hin : inCube p α
      · have hci : cubeInd p α = 0 := by simp [cubeInd, hin]
        rw [hci]
        simp
      · have hci : cubeInd p α = 1 := by simp [cubeInd, hin]
        rw [hci, disjFam_cons_cov h hin]
        simp

/-- La transformada del indicador de una familia disjunta es la suma de las
transformadas de los cubos. -/
theorem walsh_famInd (n : Nat) (U : List (Pat n)) (α : Assignment n) :
    walsh n (fun x => (U.map (fun p => cubeInd p x)).sum) α
      = (U.map (fun p => walsh n (cubeInd p) α)).sum := by
  have hfun : (fun x : Assignment n => (U.map (fun p => cubeInd p x)).sum)
      = fun x => ((U.map cubeInd).map (fun g => g x)).sum := by
    funext x
    rw [List.map_map]
    rfl
  rw [hfun, walsh_list_sum n (U.map cubeInd) α, List.map_map]
  rfl

/-! ## Lemas de conteo sobre listas -/

theorem filter_length_le_of_imp {γ : Type} (p q : γ → Bool) :
    (l : List γ) → (∀ x, p x = true → q x = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.zero_le _
  | x :: t, h => by
      have ih := filter_length_le_of_imp p q t h
      cases hp : p x
      · rw [List.filter_cons_of_neg (by simp [hp])]
        cases hq : q x
        · rw [List.filter_cons_of_neg (by simp [hq])]
          exact ih
        · rw [List.filter_cons_of_pos (by simp [hq]), List.length_cons]
          omega
      · have hqx : q x = true := h x hp
        rw [List.filter_cons_of_pos (by simp [hp]),
          List.filter_cons_of_pos (by simp [hqx]), List.length_cons, List.length_cons]
        omega

theorem filter_or_length_le {γ : Type} (p q : γ → Bool) : (l : List γ) →
    (l.filter (fun x => p x || q x)).length
      ≤ (l.filter p).length + (l.filter q).length
  | [] => Nat.zero_le _
  | x :: t => by
      have ih := filter_or_length_le p q t
      cases hp : p x <;> cases hq : q x
      · have h1 : (x :: t).filter (fun y => p y || q y)
            = t.filter (fun y => p y || q y) :=
          List.filter_cons_of_neg (p := fun y => p y || q y) (a := x) (l := t) (by simp [hp, hq])
        have h2 : (x :: t).filter p = t.filter p :=
          List.filter_cons_of_neg (p := p) (a := x) (l := t) (by simp [hp])
        have h3 : (x :: t).filter q = t.filter q :=
          List.filter_cons_of_neg (p := q) (a := x) (l := t) (by simp [hq])
        rw [h1, h2, h3]
        exact ih
      · have h1 : (x :: t).filter (fun y => p y || q y)
            = x :: t.filter (fun y => p y || q y) :=
          List.filter_cons_of_pos (p := fun y => p y || q y) (a := x) (l := t) (by simp [hp, hq])
        have h2 : (x :: t).filter p = t.filter p :=
          List.filter_cons_of_neg (p := p) (a := x) (l := t) (by simp [hp])
        have h3 : (x :: t).filter q = x :: t.filter q :=
          List.filter_cons_of_pos (p := q) (a := x) (l := t) (by simp [hq])
        rw [h1, h2, h3]
        simp only [List.length_cons]
        omega
      · have h1 : (x :: t).filter (fun y => p y || q y)
            = x :: t.filter (fun y => p y || q y) :=
          List.filter_cons_of_pos (p := fun y => p y || q y) (a := x) (l := t) (by simp [hp, hq])
        have h2 : (x :: t).filter p = x :: t.filter p :=
          List.filter_cons_of_pos (p := p) (a := x) (l := t) (by simp [hp])
        have h3 : (x :: t).filter q = t.filter q :=
          List.filter_cons_of_neg (p := q) (a := x) (l := t) (by simp [hq])
        rw [h1, h2, h3]
        simp only [List.length_cons]
        omega
      · have h1 : (x :: t).filter (fun y => p y || q y)
            = x :: t.filter (fun y => p y || q y) :=
          List.filter_cons_of_pos (p := fun y => p y || q y) (a := x) (l := t) (by simp [hp, hq])
        have h2 : (x :: t).filter p = x :: t.filter p :=
          List.filter_cons_of_pos (p := p) (a := x) (l := t) (by simp [hp])
        have h3 : (x :: t).filter q = x :: t.filter q :=
          List.filter_cons_of_pos (p := q) (a := x) (l := t) (by simp [hq])
        rw [h1, h2, h3]
        simp only [List.length_cons]
        omega

theorem exists_ne_zero_of_sum_ne_zero : (l : List Int) → l.sum ≠ 0 →
    ∃ a ∈ l, a ≠ 0
  | [], h => absurd rfl h
  | a :: t, h => by
      by_cases ha : a = 0
      · rw [List.sum_cons, ha, Int.zero_add] at h
        obtain ⟨b, hb, hbz⟩ := exists_ne_zero_of_sum_ne_zero t h
        exact ⟨b, List.mem_cons_of_mem _ hb, hbz⟩
      · exact ⟨a, List.mem_cons_self, ha⟩

/-- Cota de unión: el soporte de una suma de funciones está en la unión de los
soportes. -/
theorem suppCoord_sum_le {n : Nat} : (L : List (Assignment n → Int)) →
    ((allAssignments n).filter
        (fun α => decide ((L.map (fun g => g α)).sum ≠ 0))).length
      ≤ (L.map (fun g => ((allAssignments n).filter (fun α => decide (g α ≠ 0))).length)).sum
  | [] => by
      have h0 : (fun α : Assignment n => decide ((([] : List (Assignment n → Int)).map
            (fun g => g α)).sum ≠ 0)) = fun _ => false := by
        funext α
        rfl
      rw [h0, List.filter_eq_nil_iff.mpr (fun a _ h => absurd h (by simp))]
      simp
  | g :: t => by
      have ih := suppCoord_sum_le t
      have hfun : (fun α : Assignment n => decide (((g :: t).map (fun h => h α)).sum ≠ 0))
          = fun α => decide ((g α + (t.map (fun h => h α)).sum) ≠ 0) := by
        funext α
        rw [List.map_cons, List.sum_cons]
      rw [hfun]
      have himp : ∀ α : Assignment n,
          decide ((g α + (t.map (fun h => h α)).sum) ≠ 0) = true →
            (decide (g α ≠ 0) || decide ((t.map (fun h => h α)).sum ≠ 0)) = true := by
        intro α hα
        rw [decide_eq_true_iff] at hα
        cases h1 : decide (g α ≠ 0) with
        | true => rfl
        | false =>
            have hg0 : g α = 0 := by
              apply Classical.byContradiction
              intro hne
              rw [decide_eq_false_iff_not] at h1
              exact h1 hne
            have hT : (t.map (fun h => h α)).sum ≠ 0 := by
              intro hT0
              apply hα
              rw [hg0, hT0, Int.zero_add]
            rw [decide_eq_true_iff.mpr hT]
            rfl
      have step1 := filter_length_le_of_imp
        (fun α : Assignment n => decide ((g α + (t.map (fun h => h α)).sum) ≠ 0))
        (fun α : Assignment n => decide (g α ≠ 0) || decide ((t.map (fun h => h α)).sum ≠ 0))
        (allAssignments n) himp
      have step2 := filter_or_length_le
        (fun α : Assignment n => decide (g α ≠ 0))
        (fun α : Assignment n => decide ((t.map (fun h => h α)).sum ≠ 0))
        (allAssignments n)
      rw [List.map_cons, List.sum_cons]
      exact Nat.le_trans step1 (Nat.le_trans step2 (Nat.add_le_add_left ih _))

/-- Cota de unión sobre una familia de patrones: las `α` cubiertas por algún
`suppIn p` se cuentan por la suma de los cardinales. -/
theorem anySupp_filter_le {n : Nat} : (U : List (Pat n)) → (l : List (Assignment n)) →
    (l.filter (fun α => U.any (fun p => suppIn p α))).length
      ≤ (U.map (fun p => (l.filter (fun α => suppIn p α)).length)).sum
  | [], l => by
      have h0 : (fun α : Assignment n => ([] : List (Pat n)).any (fun p => suppIn p α))
          = fun _ => false := by
        funext α
        rfl
      rw [h0, List.filter_eq_nil_iff.mpr (fun a _ h => absurd h (by simp))]
      simp
  | p :: U, l => by
      have ih := anySupp_filter_le U l
      have hfun : (fun α : Assignment n => (p :: U).any (fun q => suppIn q α))
          = fun α => (suppIn p α || U.any (fun q => suppIn q α)) := by
        funext α
        rw [List.any_cons]
      rw [hfun]
      have step := filter_or_length_le (fun α : Assignment n => suppIn p α)
        (fun α : Assignment n => U.any (fun q => suppIn q α)) l
      rw [List.map_cons, List.sum_cons]
      exact Nat.le_trans step (Nat.add_le_add_left ih _)

/-! ## Prop. 3.1(c): cota de dispersión de una DSOP -/

/-- **Prop. 3.1(c)**: si `U` es una familia disjunta de `K` cubos con anchos `k(p)`,
el indicador de la unión tiene a lo sumo `Σ_{p ∈ U} 2^{k(p)}` coeficientes de Fourier
no nulos. -/
theorem fourierSparsity_le_of_disjFam {n : Nat} (U : List (Pat n)) (_hU : disjFam n U) :
    fourierSparsity n (fun x => (U.map (fun p => cubeInd p x)).sum)
      ≤ (U.map (fun p => 2 ^ fixedCount n p)).sum := by
  have hstep1 : ((allAssignments n).filter
        (fun α => decide (walsh n (fun x => (U.map (fun p => cubeInd p x)).sum) α ≠ 0))).length
      ≤ ((allAssignments n).filter (fun α => U.any (fun p => suppIn p α))).length := by
    apply filter_length_le_of_imp
    intro α hα
    rw [decide_eq_true_iff] at hα
    rw [walsh_famInd n U α] at hα
    obtain ⟨w, hw, hwne⟩ := exists_ne_zero_of_sum_ne_zero _ hα
    rw [List.mem_map] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    rw [List.any_eq_true]
    exact ⟨p, hp, (walsh_cubeInd_ne_zero_iff p α).mp hwne⟩
  have hstep2 := anySupp_filter_le U (allAssignments n)
  have hstep3 : (U.map (fun p => ((allAssignments n).filter
        (fun α => suppIn p α)).length)).sum
      = (U.map (fun p => 2 ^ fixedCount n p)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    exact satCount_suppIn p
  calc fourierSparsity n (fun x => (U.map (fun p => cubeInd p x)).sum)
      = ((allAssignments n).filter (fun α => decide
          (walsh n (fun x => (U.map (fun p => cubeInd p x)).sum) α ≠ 0))).length := rfl
    _ ≤ ((allAssignments n).filter (fun α => U.any (fun p => suppIn p α))).length := hstep1
    _ ≤ (U.map (fun p => ((allAssignments n).filter
          (fun α => suppIn p α)).length)).sum := hstep2
    _ = (U.map (fun p => 2 ^ fixedCount n p)).sum := hstep3

/-- **Prop. 3.1(c) para una DSOP**: si `U` es una DSOP de `g`, el indicador de `g`
tiene a lo sumo `Σ_{p ∈ U} 2^{k(p)}` coeficientes no nulos. -/
theorem fourierSparsity_isDsop {n : Nat} {U : List (Pat n)} {g : Assignment n → Bool}
    (h : isDsop n U g) :
    fourierSparsity n (fun x => if g x then (1 : Int) else 0)
      ≤ (U.map (fun p => 2 ^ fixedCount n p)).sum := by
  have hg : (fun x : Assignment n => if g x then (1 : Int) else 0)
      = fun x => (U.map (fun p => cubeInd p x)).sum := by
    funext x
    have hcov : g x = cov n U x := by
      apply bool_eq_of_iff
      rw [h.1 x, cov_eq_true_iff]
    rw [hcov]
    exact (cubeInd_sum_eq_cov n U (disjFam_of_isDsop h) x).symm
  rw [hg]
  exact fourierSparsity_le_of_disjFam U (disjFam_of_isDsop h)

/-- Cota para la región prohibida de una CNF vía la DSOP de COVERTRACE. -/
theorem fourierSparsity_trace_le (n : Nat) (F : CNF n) :
    fourierSparsity n (fun x => if falsifies F x then (1 : Int) else 0)
      ≤ ((trace n F).map (fun p => 2 ^ fixedCount n p)).sum :=
  fourierSparsity_isDsop (trace_isDsop n F)

/-! ## Teo. 3.3: la cláusula ancha -/

theorem fixedCount_clausePattern : (n : Nat) → (C : Clause n) →
    fixedCount n (clausePattern C) = litCount n C
  | 0, C => rfl
  | n + 1, C => by
      have ih := fixedCount_clausePattern n (fun i => C i.succ)
      have hcomp : (fun i : Fin n => clausePattern C i.succ)
          = clausePattern (fun i => C i.succ) := rfl
      show (if clausePattern C 0 = none then 0 else 1)
          + fixedCount n (fun i => clausePattern C i.succ)
        = (match C 0 with | none => 0 | some _ => 1) + litCount n (fun i => C i.succ)
      rw [hcomp, ih]
      cases hC : C 0 with
      | none =>
          have h0 : clausePattern C 0 = none := by simp [clausePattern, hC]
          rw [if_pos h0]
      | some s =>
          have h0 : clausePattern C 0 ≠ none := by simp [clausePattern, hC]
          rw [if_neg h0]

/-- **Teo. 3.3**: una cláusula de ancho `w` (su región prohibida es un cubo con `w`
coordenadas fijadas) tiene exactamente `2^w` coeficientes de Fourier no nulos. -/
theorem fourierSparsity_clauseInd {n : Nat} (C : Clause n) :
    fourierSparsity n (fun x => if clauseFalse C x then (1 : Int) else 0)
      = 2 ^ litCount n C := by
  have hfun : (fun x : Assignment n => if clauseFalse C x then (1 : Int) else 0)
      = cubeInd (clausePattern C) := by
    funext x
    rw [clauseFalse_eq_inCube]
    rfl
  rw [hfun, fourierSparsity_cubeInd, fixedCount_clausePattern]

/-! ## Comprobaciones por evaluación -/

/-- `n = 2`, `p = (x₁ = 1)` (una coordenada fijada): `2^1 = 2` coeficientes no nulos. -/
example : fourierSparsity 2 (cubeInd (fun i : Fin 2 => if i = 0 then some true else none))
    = 2 := by decide

/-- `n = 2`, el cubo total (`p ≡ none`): `1` coeficiente no nulo (sólo `α = 0`). -/
example : fourierSparsity 2 (cubeInd (fun _ : Fin 2 => none)) = 1 := by decide

/-- Cláusula de ancho 3 sobre 3 variables: `2^3 = 8` coeficientes no nulos. -/
example : fourierSparsity 3 (fun x => if clauseFalse
      (mk3 (some .pos) (some .neg) (some .pos)) x then (1 : Int) else 0) = 8 := by decide

/-- Cláusula `(x₁ ∨ ¬x₂)` con `x₃` ausente (ancho 2): `2^2 = 4` coeficientes. -/
example : fourierSparsity 3 (fun x => if clauseFalse
      (mk3 (some .pos) (some .neg) none) x then (1 : Int) else 0) = 4 := by decide

end Riveros.SAT
