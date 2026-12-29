import Riveros.Dfcnf

/-!
# P8.1 — Transformada de Walsh–Hadamard sobre ℤ

Fuente: O. Riveros,
- *Conexiones SAT–COVERTRACE* §6 y *COVERTRACE-SAT* §9 (espectro de Fourier de las
  funciones booleanas);
- *Complejidad de representaciones de la Ecuación SAT* §3.1(c) (soporte de Fourier de un
  cubo).

Para evitar ℝ se trabaja sobre `Int`: el carácter `χ_α(x) = (-1)^{α·x}` es ±1 y la
transformada es

  `walsh f α = Σ_x (-1)^{α·x} f x`.

Contenido:

- `dot` (producto escalar en `{0,1}^n` módulo 2), `sign` (el carácter).
- `sumAll`: suma sobre `Assignment n` (recursiva, sin Mathlib) con sus leyes.
- **`sumAll_sign_zero`** (ortogonalidad de caracteres): `Σ_x χ_α(x) = 2^n` si `α = 0` y
  `0` si no.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Producto escalar módulo 2 y caracteres -/

/-- Producto escalar en `{0,1}^n` módulo 2 (suma de `α_i·x_i` en `ℤ_2`). -/
def dot : (n : Nat) → (Assignment n) → (Assignment n) → Bool
  | 0, _, _ => false
  | n + 1, a, b => (a 0 && b 0) ^^ dot n (fun i => a i.succ) (fun i => b i.succ)

theorem dot_zero_left : (n : Nat) → (x : Assignment n) → dot n (fun _ => false) x = false
  | 0, _ => rfl
  | n + 1, x => by
      simp only [dot]
      rw [dot_zero_left n (fun i => x i.succ)]
      rfl

theorem dot_xor_left : (n : Nat) → (a b x : Assignment n) →
    dot n (fun i => a i ^^ b i) x = (dot n a x ^^ dot n b x)
  | 0, _, _, _ => rfl
  | n + 1, a, b, x => by
      simp only [dot]
      rw [dot_xor_left n (fun i => a i.succ) (fun i => b i.succ) (fun i => x i.succ)]
      cases a 0 <;> cases b 0 <;> cases x 0 <;>
        cases dot n (fun i => a i.succ) (fun i => x i.succ) <;>
        cases dot n (fun i => b i.succ) (fun i => x i.succ) <;> rfl

theorem dot_xor_right : (n : Nat) → (a x y : Assignment n) →
    dot n a (fun i => x i ^^ y i) = (dot n a x ^^ dot n a y)
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
      simp only [dot]
      rw [dot_xor_right n (fun i => a i.succ) (fun i => x i.succ) (fun i => y i.succ)]
      cases a 0 <;> cases x 0 <;> cases y 0 <;>
        cases dot n (fun i => a i.succ) (fun i => x i.succ) <;>
        cases dot n (fun i => a i.succ) (fun i => y i.succ) <;> rfl

theorem dot_comm : (n : Nat) → (a b : Assignment n) → dot n a b = dot n b a
  | 0, _, _ => rfl
  | n + 1, a, b => by
      simp only [dot]
      rw [dot_comm n (fun i => a i.succ) (fun i => b i.succ)]
      cases a 0 <;> cases b 0 <;> rfl

/-- El carácter `χ_α(x) = (-1)^{α·x}` con signo entero. -/
def sign {n : Nat} (α x : Assignment n) : Int := if dot n α x then -1 else 1

theorem sign_zero_left {n : Nat} (x : Assignment n) : sign (n := n) (fun _ => false) x = 1 := by
  rw [sign, dot_zero_left]
  rfl

theorem sign_mul {n : Nat} (α β x : Assignment n) :
    sign α x * sign β x = sign (fun i => α i ^^ β i) x := by
  rw [sign, sign, sign, dot_xor_left]
  cases dot n α x <;> cases dot n β x <;> rfl

theorem sign_sq {n : Nat} (α x : Assignment n) : sign α x * sign α x = 1 := by
  rw [sign]
  cases dot n α x <;> rfl

theorem sign_mul_right {n : Nat} (α x y : Assignment n) :
    sign α (fun i => x i ^^ y i) = sign α x * sign α y := by
  rw [sign, sign, sign, dot_xor_right]
  cases dot n α x <;> cases dot n α y <;> rfl

theorem sign_comm {n : Nat} (α x : Assignment n) : sign α x = sign x α := by
  rw [sign, sign, dot_comm]

theorem sign_consAssign {n : Nat} (a0 : Bool) (β : Assignment n) (b : Bool)
    (a : Assignment n) :
    sign (consAssign a0 β) (consAssign b a)
      = if (a0 && b) ^^ dot n β a then (-1 : Int) else 1 := by
  rw [sign]
  rfl

/-- Vector unitario en la coordenada `i`. -/
def unitVec {n : Nat} (i : Fin n) : Assignment n :=
  fun j => if j = i then true else false

theorem dot_unitVec : (n : Nat) → (α : Assignment n) → (i : Fin n) →
    dot n α (unitVec i) = α i
  | 0, α, i => i.elim0
  | n + 1, α, i => by
      cases i using Fin.cases with
      | zero =>
          simp only [dot]
          have h0 : unitVec (0 : Fin (n + 1)) 0 = true := by simp [unitVec]
          have htail : (fun j : Fin n => unitVec (0 : Fin (n + 1)) j.succ)
              = fun _ => false := by
            funext j
            show (if j.succ = (0 : Fin (n + 1)) then true else false) = false
            rw [if_neg (Fin.succ_ne_zero j)]
          rw [h0, htail, dot_comm n (fun i => α i.succ) (fun _ => false), dot_zero_left n]
          cases α 0 <;> rfl
      | succ k =>
          simp only [dot]
          have h0 : unitVec (k.succ : Fin (n + 1)) 0 = false := by
            show (if (0 : Fin (n + 1)) = k.succ then true else false) = false
            rw [if_neg (fun hh => Fin.succ_ne_zero k hh.symm)]
          have htail : (fun j : Fin n => unitVec (k.succ : Fin (n + 1)) j.succ)
              = unitVec k := by
            funext j
            show (if j.succ = k.succ then true else false) = (if j = k then true else false)
            by_cases hj : j = k
            · subst hj; simp
            · have h2 : j.succ ≠ k.succ := fun hh => hj (Fin.succ_inj.mp hh)
              simp [hj, h2]
          rw [h0, htail, dot_unitVec n (fun j => α j.succ) k]
          simp

theorem flipAt_eq_xor {n : Nat} (i : Fin n) (x : Assignment n) :
    flipAt i x = fun j => x j ^^ (unitVec i j) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [flipAt, unitVec]
  · simp [flipAt, hj, unitVec]

theorem dot_flipAt (n : Nat) (α : Assignment n) (i : Fin n) (x : Assignment n) :
    dot n α (flipAt i x) = (dot n α x ^^ α i) := by
  rw [flipAt_eq_xor, dot_xor_right, dot_unitVec]

/-- El carácter cambia de signo al voltear una coordenada donde `α` vale `true`. -/
theorem sign_flipAt {n : Nat} {α : Assignment n} {i : Fin n} (hα : α i = true)
    (x : Assignment n) : sign α (flipAt i x) = - sign α x := by
  rw [sign, sign, dot_flipAt, hα]
  cases dot n α x <;> rfl

/-! ## Sumas sobre `Assignment n` -/

/-- Suma de una función entera sobre todas las asignaciones de `n` variables. -/
def sumAll : (n : Nat) → (Assignment n → Int) → Int
  | 0, f => f (fun i => i.elim0)
  | n + 1, f => sumAll n (fun a => f (consAssign false a))
      + sumAll n (fun a => f (consAssign true a))

theorem sumAll_succ (n : Nat) (f : Assignment (n + 1) → Int) :
    sumAll (n + 1) f = sumAll n (fun a => f (consAssign false a))
      + sumAll n (fun a => f (consAssign true a)) := rfl

theorem sumAll_congr : (n : Nat) → {f g : Assignment n → Int} → (∀ x, f x = g x) →
    sumAll n f = sumAll n g
  | 0, f, g, h => h _
  | n + 1, f, g, h => by
      rw [sumAll_succ, sumAll_succ]
      rw [sumAll_congr n (fun a => h (consAssign false a)),
        sumAll_congr n (fun a => h (consAssign true a))]

theorem sumAll_zero (n : Nat) : sumAll n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [sumAll_succ]; simp [ih]

theorem sumAll_add : (n : Nat) → (f g : Assignment n → Int) →
    sumAll n (fun x => f x + g x) = sumAll n f + sumAll n g
  | 0, f, g => rfl
  | n + 1, f, g => by
      rw [sumAll_succ, sumAll_succ, sumAll_succ]
      have h1 := sumAll_add n (fun a => f (consAssign false a)) (fun a => g (consAssign false a))
      have h2 := sumAll_add n (fun a => f (consAssign true a)) (fun a => g (consAssign true a))
      rw [h1, h2]
      omega

theorem sumAll_mul_left : (n : Nat) → (c : Int) → (f : Assignment n → Int) →
    sumAll n (fun x => c * f x) = c * sumAll n f
  | 0, c, f => rfl
  | n + 1, c, f => by
      rw [sumAll_succ, sumAll_succ, sumAll_mul_left n c (fun a => f (consAssign false a)),
        sumAll_mul_left n c (fun a => f (consAssign true a))]
      rw [Int.mul_add]

theorem sumAll_mul_right : (n : Nat) → (c : Int) → (f : Assignment n → Int) →
    sumAll n (fun x => f x * c) = sumAll n f * c
  | 0, c, f => rfl
  | n + 1, c, f => by
      rw [sumAll_succ, sumAll_succ, sumAll_mul_right n c (fun a => f (consAssign false a)),
        sumAll_mul_right n c (fun a => f (consAssign true a))]
      rw [Int.add_mul]

theorem sumAll_neg (n : Nat) (f : Assignment n → Int) :
    sumAll n (fun x => - f x) = - sumAll n f := by
  have := sumAll_mul_left n (-1) f
  have hfun : (fun x : Assignment n => (-1) * f x) = fun x => - f x := by
    funext x; rw [Int.neg_one_mul]
  rw [hfun] at this
  rw [this, Int.neg_one_mul]

theorem sumAll_const (n : Nat) (c : Int) : sumAll n (fun _ => c) = (2 : Int) ^ n * c := by
  induction n with
  | zero => simp [sumAll]
  | succ m ih =>
      rw [sumAll_succ, ih]
      show (2 : Int) ^ m * c + (2 : Int) ^ m * c = (2 : Int) ^ (m + 1) * c
      rw [Int.pow_succ]
      have h : (2 : Int) ^ m * 2 = 2 ^ m + 2 ^ m := by rw [Int.mul_comm, Int.two_mul]
      rw [h, Int.add_mul]

/-! ## La asignación nula y la ortogonalidad de caracteres -/

/-- Asignación constante `false`. -/
def zeroA (n : Nat) : Assignment n := fun _ => false

/-- Predicado booleano «`α` es la asignación nula». -/
def isZeroA {n : Nat} (α : Assignment n) : Bool := allFin n (fun i => !α i)

theorem isZeroA_iff {n : Nat} (α : Assignment n) : isZeroA α = true ↔ α = zeroA n := by
  rw [isZeroA, allFin_eq_true]
  constructor
  · intro h
    funext i
    have := h i
    cases hα : α i <;> simp_all [zeroA]
  · intro h i
    rw [h]
    simp [zeroA]

theorem isZeroA_zeroA (n : Nat) : isZeroA (zeroA n) = true :=
  (isZeroA_iff _).mpr rfl

theorem isZeroA_consAssign_true {n : Nat} (β : Assignment n) :
    isZeroA (consAssign true β) = false := by
  cases h : isZeroA (consAssign true β) with
  | false => rfl
  | true =>
      rw [isZeroA_iff] at h
      have h0 := congrFun h 0
      rw [consAssign_zero] at h0
      exact Bool.noConfusion h0

theorem isZeroA_consAssign_false {n : Nat} (β : Assignment n) :
    isZeroA (consAssign false β) = isZeroA β := by
  cases h : isZeroA β with
  | true =>
      have hβ := (isZeroA_iff β).mp h
      rw [isZeroA_iff]
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          show consAssign false β j.succ = zeroA (n + 1) j.succ
          rw [consAssign_succ]
          exact congrFun hβ j
  | false =>
      cases h2 : isZeroA (consAssign false β) with
      | false => rfl
      | true =>
          exfalso
          rw [isZeroA_iff] at h2
          have hβ : β = zeroA n := by
            funext j
            have := congrFun h2 j.succ
            rw [consAssign_succ] at this
            exact this
          rw [hβ] at h
          rw [isZeroA_zeroA] at h
          exact Bool.noConfusion h

theorem isZeroA_xor {n : Nat} (α β : Assignment n) :
    isZeroA (fun i => α i ^^ β i) = true ↔ α = β := by
  rw [isZeroA_iff]
  constructor
  · intro h
    funext i
    have h2 : (α i ^^ β i) = false := congrFun h i
    show α i = β i
    cases hα : α i <;> cases hβ : β i <;> simp_all
  · intro h
    rw [h]
    funext i
    show (β i ^^ β i) = zeroA n i
    rw [Bool.xor_self]
    rfl

/-- Suma de `if (c ^^ dot β x) then -1 else 1`. -/
theorem sumAll_sign_const_xor (n : Nat) (c : Bool) (β : Assignment n) :
    sumAll n (fun x => if (c ^^ dot n β x) then (-1 : Int) else 1)
      = if c then - (sumAll n (fun x => sign β x)) else (sumAll n (fun x => sign β x)) := by
  cases c with
  | false =>
      have hfun : (fun x : Assignment n => if (false ^^ dot n β x) then (-1 : Int) else 1)
          = fun x => sign β x := by
        funext x
        show (if (false ^^ dot n β x) then (-1 : Int) else 1) = (if dot n β x then -1 else 1)
        rw [Bool.false_xor]
      rw [hfun]
      rfl
  | true =>
      rw [if_pos rfl]
      have hfun : (fun x : Assignment n => if (true ^^ dot n β x) then (-1 : Int) else 1)
          = fun x => - (sign β x) := by
        funext x
        show (if (true ^^ dot n β x) then (-1 : Int) else 1)
          = -(if dot n β x then (-1 : Int) else 1)
        cases dot n β x <;> rfl
      rw [hfun]
      exact sumAll_neg n (fun x => sign β x)

theorem sumAll_sign_cons (n : Nat) (a0 : Bool) (β : Assignment n) :
    sumAll (n + 1) (fun x => sign (consAssign a0 β) x)
      = if a0 then 0 else 2 * sumAll n (fun x => sign β x) := by
  rw [sumAll_succ]
  have hb : ∀ b : Bool,
      sumAll n (fun a => sign (consAssign a0 β) (consAssign b a))
        = if (a0 && b) then - (sumAll n (fun x => sign β x))
          else (sumAll n (fun x => sign β x)) := by
    intro b
    have hfun : (fun a : Assignment n => sign (consAssign a0 β) (consAssign b a))
        = fun a => if (a0 && b) ^^ dot n β a then (-1 : Int) else 1 := by
      funext a
      exact sign_consAssign a0 β b a
    rw [hfun]
    exact sumAll_sign_const_xor n (a0 && b) β
  rw [hb false, hb true]
  cases a0 <;> simp <;> omega

/-- **Ortogonalidad de los caracteres**: `Σ_x χ_α(x) = 2^n` si `α = 0`, y `0` si no. -/
theorem sumAll_sign_zero : (n : Nat) → (α : Assignment n) →
    sumAll n (fun x => sign α x) = if isZeroA α then (2 : Int) ^ n else 0
  | 0, α => by
      have h : isZeroA α = true := (isZeroA_iff α).mpr (by funext i; exact i.elim0)
      rw [if_pos h]
      show (if dot 0 α (fun i => i.elim0) then (-1 : Int) else 1) = (2 : Int) ^ 0
      rfl
  | n + 1, α => by
      have e : α = consAssign (α 0) (fun i => α i.succ) := (consAssign_eta α).symm
      rw [e, sumAll_sign_cons n (α 0) (fun i => α i.succ),
        sumAll_sign_zero n (fun i => α i.succ)]
      cases h0 : α 0 with
      | false =>
          rw [isZeroA_consAssign_false]
          simp only [if_neg (by decide : ¬ ((false : Bool) = true))]
          cases hβ : isZeroA (fun i => α i.succ) <;> simp [hβ]
          rw [Int.pow_succ]
          exact Int.mul_comm _ _
      | true =>
          rw [isZeroA_consAssign_true]
          simp

/-- **Ortogonalidad**, forma `α, β`: `Σ_x χ_α(x) χ_β(x) = if α = β then 2^n else 0`. -/
theorem orthogonality (n : Nat) (α β : Assignment n) :
    sumAll n (fun x => sign α x * sign β x)
      = if isZeroA (fun i => α i ^^ β i) then (2 : Int) ^ n else 0 := by
  have hfun : (fun x : Assignment n => sign α x * sign β x)
      = fun x => sign (fun i => α i ^^ β i) x := by
    funext x
    exact sign_mul α β x
  rw [hfun, sumAll_sign_zero n (fun i => α i ^^ β i)]

theorem isZeroA_consAssign {n : Nat} (b : Bool) (β : Assignment n) :
    isZeroA (consAssign b β) = ((!b) && isZeroA β) := by
  cases b with
  | false => rw [isZeroA_consAssign_false]; rfl
  | true => rw [isZeroA_consAssign_true]; rfl

theorem xor_consAssign (b b' : Bool) {n : Nat} (β β' : Assignment n) :
    (fun i => consAssign b β i ^^ consAssign b' β' i)
      = consAssign (b ^^ b') (fun j => β j ^^ β' j) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-! ## Intercambio de sumas -/

theorem sumAll_swap : (n : Nat) → (g : Assignment n → Assignment n → Int) →
    sumAll n (fun x => sumAll n (fun y => g x y))
      = sumAll n (fun y => sumAll n (fun x => g x y))
  | 0, g => rfl
  | n + 1, g => by
      have hA : (fun a : Assignment n => sumAll (n + 1) (fun y => g (consAssign false a) y))
          = fun a => sumAll n (fun b => g (consAssign false a) (consAssign false b))
              + sumAll n (fun b => g (consAssign false a) (consAssign true b)) := by
        funext a
        exact sumAll_succ n _
      have hB : (fun a : Assignment n => sumAll (n + 1) (fun y => g (consAssign true a) y))
          = fun a => sumAll n (fun b => g (consAssign true a) (consAssign false b))
              + sumAll n (fun b => g (consAssign true a) (consAssign true b)) := by
        funext a
        exact sumAll_succ n _
      have hL : sumAll (n + 1) (fun x => sumAll (n + 1) (fun y => g x y))
          = sumAll n (fun a => sumAll n (fun b => g (consAssign false a) (consAssign false b)))
            + sumAll n (fun a => sumAll n (fun b => g (consAssign false a) (consAssign true b)))
            + (sumAll n (fun a => sumAll n (fun b => g (consAssign true a) (consAssign false b)))
              + sumAll n (fun a => sumAll n (fun b => g (consAssign true a) (consAssign true b)))) := by
        rw [sumAll_succ]
        rw [hA, sumAll_add, hB, sumAll_add]
      have hR : sumAll (n + 1) (fun y => sumAll (n + 1) (fun x => g x y))
          = sumAll n (fun b => sumAll n (fun a => g (consAssign false a) (consAssign false b)))
            + sumAll n (fun b => sumAll n (fun a => g (consAssign true a) (consAssign false b)))
            + (sumAll n (fun b => sumAll n (fun a => g (consAssign false a) (consAssign true b)))
              + sumAll n (fun b => sumAll n (fun a => g (consAssign true a) (consAssign true b)))) := by
        rw [sumAll_succ]
        have hA' : (fun a : Assignment n => sumAll (n + 1) (fun x => g x (consAssign false a)))
            = fun a => sumAll n (fun b => g (consAssign false b) (consAssign false a))
                + sumAll n (fun b => g (consAssign true b) (consAssign false a)) := by
          funext a
          exact sumAll_succ n _
        have hB' : (fun a : Assignment n => sumAll (n + 1) (fun x => g x (consAssign true a)))
            = fun a => sumAll n (fun b => g (consAssign false b) (consAssign true a))
                + sumAll n (fun b => g (consAssign true b) (consAssign true a)) := by
          funext a
          exact sumAll_succ n _
        rw [hA', sumAll_add, hB', sumAll_add]
      rw [hL, hR]
      have sw : ∀ a0 b0 : Bool,
          sumAll n (fun a => sumAll n (fun b => g (consAssign a0 a) (consAssign b0 b)))
            = sumAll n (fun b => sumAll n (fun a => g (consAssign a0 a) (consAssign b0 b))) :=
        fun a0 b0 => sumAll_swap n (fun a b => g (consAssign a0 a) (consAssign b0 b))
      rw [sw false false, sw false true, sw true false, sw true true]
      have hc1 : sumAll n (fun b => sumAll n (fun a => g (consAssign false a) (consAssign true b)))
          = sumAll n (fun b => sumAll n (fun a => g (consAssign false a) (consAssign true b))) := rfl
      omega

/-- Suma de un «delta de Kronecker»: solo sobrevive el término `y = x`. -/
theorem sumAll_single : (n : Nat) → (x : Assignment n) → (c : Int) →
    sumAll n (fun y => if isZeroA (fun i => y i ^^ x i) then c else 0) = c
  | 0, x, c => rfl
  | n + 1, x, c => by
      rw [sumAll_succ]
      have ex : x = consAssign (x 0) (fun j => x j.succ) := (consAssign_eta x).symm
      rw [ex]
      have hb : ∀ b : Bool,
          sumAll n (fun y' : Assignment n =>
              if isZeroA (fun i => consAssign b y' i
                  ^^ consAssign (x 0) (fun j => x j.succ) i) then c else 0)
            = if (b ^^ x 0) then 0
              else sumAll n (fun y' : Assignment n =>
                if isZeroA (fun j => y' j ^^ x j.succ) then c else 0) := by
        intro b
        have hfun : (fun y' : Assignment n =>
              if isZeroA (fun i => consAssign b y' i
                ^^ consAssign (x 0) (fun j => x j.succ) i) then c else 0)
            = fun y' => if ((!(b ^^ x 0)) && isZeroA (fun j => y' j ^^ x j.succ)) = true
                then c else 0 := by
          funext y'
          rw [xor_consAssign, isZeroA_consAssign]
        rw [hfun]
        cases hbx : (b ^^ x 0) with
        | false =>
            have h1 : (fun y' : Assignment n =>
                  if ((!false) && isZeroA (fun j => y' j ^^ x j.succ)) = true then c else 0)
                = fun y' => if isZeroA (fun j => y' j ^^ x j.succ) = true then c else 0 := by
              funext y'
              simp
            simp only [h1]
            simp
        | true =>
            have h1 : (fun y' : Assignment n =>
                  if ((!true) && isZeroA (fun j => y' j ^^ x j.succ)) = true then c else 0)
                = fun _ => (0 : Int) := by
              funext y'
              simp
            simp only [h1, sumAll_zero]
            simp
      rw [hb false, hb true]
      cases h0 : (x 0) with
      | false => simpa using sumAll_single n (fun j => x j.succ) c
      | true => simpa using sumAll_single n (fun j => x j.succ) c

/-! ## La transformada de Walsh–Hadamard -/

/-- Transformada de Walsh–Hadamard: `walsh f α = Σ_x χ_α(x) f(x)`. -/
def walsh (n : Nat) (f : Assignment n → Int) (α : Assignment n) : Int :=
  sumAll n (fun x => sign α x * f x)

/-- **Inversión** (sin divisiones): `Σ_α f̂(α) χ_α(x) = 2^n f(x)`. -/
theorem walsh_inversion (n : Nat) (f : Assignment n → Int) (x : Assignment n) :
    sumAll n (fun α => walsh n f α * sign α x) = (2 : Int) ^ n * f x := by
  have s1 : sumAll n (fun α => walsh n f α * sign α x)
      = sumAll n (fun α => sumAll n (fun y => (sign α y * f y) * sign α x)) := by
    apply sumAll_congr
    intro α
    exact (sumAll_mul_right n (sign α x) (fun y => sign α y * f y)).symm
  rw [s1, sumAll_swap n (fun α y => (sign α y * f y) * sign α x)]
  have s2 : sumAll n (fun y => sumAll n (fun α => (sign α y * f y) * sign α x))
      = sumAll n (fun y => f y * sumAll n (fun α => sign α y * sign α x)) := by
    apply sumAll_congr
    intro y
    have hfun : (fun α : Assignment n => (sign α y * f y) * sign α x)
        = fun α => f y * (sign α y * sign α x) := by
      funext α
      ac_rfl
    rw [hfun]
    exact sumAll_mul_left n (f y) (fun α => sign α y * sign α x)
  rw [s2]
  have s3 : sumAll n (fun y => f y * sumAll n (fun α => sign α y * sign α x))
      = sumAll n (fun y => if isZeroA (fun i => y i ^^ x i)
          then (2 : Int) ^ n * f y else 0) := by
    apply sumAll_congr
    intro y
    have hfun : (fun α : Assignment n => sign α y * sign α x)
        = fun α => sign y α * sign x α := by
      funext α
      rw [sign_comm α y, sign_comm α x]
    rw [hfun, orthogonality n y x]
    by_cases hz : isZeroA (fun i => y i ^^ x i) = true
    · rw [if_pos hz, if_pos hz, Int.mul_comm]
    · rw [if_neg hz, if_neg hz, Int.mul_zero]
  rw [s3]
  have s4 : (fun y : Assignment n => if isZeroA (fun i => y i ^^ x i)
        then (2 : Int) ^ n * f y else 0)
      = fun y => if isZeroA (fun i => y i ^^ x i) then (2 : Int) ^ n * f x else 0 := by
    funext y
    by_cases hz : isZeroA (fun i => y i ^^ x i) = true
    · have hyx : y = x := (isZeroA_xor y x).mp hz
      rw [if_pos hz, if_pos hz, hyx]
    · rw [if_neg hz, if_neg hz]
  rw [s4]
  exact sumAll_single n x ((2 : Int) ^ n * f x)

/-- Delta con coeficiente: `Σ_y (if y = x then c * h y else 0) = c * h x`. -/
theorem sumAll_delta_mul (n : Nat) (x : Assignment n) (h : Assignment n → Int) (c : Int) :
    sumAll n (fun y => if isZeroA (fun i => y i ^^ x i) then c * h y else 0) = c * h x := by
  have s : (fun y : Assignment n => if isZeroA (fun i => y i ^^ x i) then c * h y else 0)
      = fun y => if isZeroA (fun i => y i ^^ x i) then c * h x else 0 := by
    funext y
    by_cases hz : isZeroA (fun i => y i ^^ x i) = true
    · have hyx : y = x := (isZeroA_xor y x).mp hz
      rw [if_pos hz, if_pos hz, hyx]
    · rw [if_neg hz, if_neg hz]
  rw [s]
  exact sumAll_single n x (c * h x)

/-- Producto de dos sumas como suma de productos. -/
theorem sumAll_mul_sumAll (n : Nat) (F G : Assignment n → Int) :
    sumAll n F * sumAll n G = sumAll n (fun x => sumAll n (fun y => F x * G y)) := by
  rw [← sumAll_mul_right n (sumAll n G) F]
  apply sumAll_congr
  intro x
  exact (sumAll_mul_left n (F x) G).symm

/-- **Parseval** (forma polarizada): `Σ_α f̂(α) ĝ(α) = 2^n Σ_x f(x) g(x)`. -/
theorem parseval (n : Nat) (f g : Assignment n → Int) :
    sumAll n (fun α => walsh n f α * walsh n g α)
      = (2 : Int) ^ n * sumAll n (fun y => f y * g y) := by
  have q1 : sumAll n (fun α => walsh n f α * walsh n g α)
      = sumAll n (fun α => sumAll n (fun x => sumAll n (fun y =>
          (sign α x * f x) * (sign α y * g y)))) := by
    apply sumAll_congr
    intro α
    exact sumAll_mul_sumAll n (fun x => sign α x * f x) (fun y => sign α y * g y)
  rw [q1, sumAll_swap n (fun α x => sumAll n (fun y => (sign α x * f x) * (sign α y * g y)))]
  have q2 : (fun x : Assignment n =>
        sumAll n (fun α => sumAll n (fun y => (sign α x * f x) * (sign α y * g y))))
      = fun x => sumAll n (fun y => sumAll n (fun α => (sign α x * f x) * (sign α y * g y))) := by
    funext x
    exact sumAll_swap n (fun α y => (sign α x * f x) * (sign α y * g y))
  rw [q2]
  have q3 : ∀ x y : Assignment n,
      sumAll n (fun α => (sign α x * f x) * (sign α y * g y))
        = (f x * g y) * (if isZeroA (fun i => x i ^^ y i) then (2 : Int) ^ n else 0) := by
    intro x y
    have hfun : (fun α : Assignment n => (sign α x * f x) * (sign α y * g y))
        = fun α => (f x * g y) * (sign α x * sign α y) := by
      funext α
      ac_rfl
    have hfun2 : (fun α : Assignment n => sign α x * sign α y)
        = fun α => sign x α * sign y α := by
      funext α
      rw [sign_comm α x, sign_comm α y]
    rw [hfun, sumAll_mul_left n (f x * g y) (fun α => sign α x * sign α y), hfun2,
      orthogonality n x y]
  have q4 : (fun x : Assignment n =>
        sumAll n (fun y => sumAll n (fun α => (sign α x * f x) * (sign α y * g y))))
      = fun x => sumAll n (fun y => (f x * g y) *
          (if isZeroA (fun i => x i ^^ y i) then (2 : Int) ^ n else 0)) := by
    funext x
    apply sumAll_congr
    intro y
    exact q3 x y
  rw [q4]
  have q5 : ∀ x : Assignment n,
      sumAll n (fun y => (f x * g y) * (if isZeroA (fun i => x i ^^ y i)
          then (2 : Int) ^ n else 0))
        = (2 : Int) ^ n * (f x * g x) := by
    intro x
    have hfun : (fun y : Assignment n => (f x * g y) *
          (if isZeroA (fun i => x i ^^ y i) then (2 : Int) ^ n else 0))
        = fun y => f x * (if isZeroA (fun i => y i ^^ x i)
            then (2 : Int) ^ n * g y else 0) := by
      funext y
      have hsym : isZeroA (fun i => x i ^^ y i) = isZeroA (fun i => y i ^^ x i) := by
        congr 1
        funext i
        exact Bool.xor_comm _ _
      rw [hsym]
      by_cases hz : isZeroA (fun i => y i ^^ x i) = true
      · rw [if_pos hz, if_pos hz]; ac_rfl
      · rw [if_neg hz, if_neg hz, Int.mul_zero, Int.mul_zero]
    rw [hfun, sumAll_mul_left n (f x) (fun y => if isZeroA (fun i => y i ^^ x i)
      then (2 : Int) ^ n * g y else 0)]
    rw [sumAll_delta_mul n x g ((2 : Int) ^ n)]
    ac_rfl
  rw [sumAll_congr n (fun x => q5 x), sumAll_mul_left n ((2 : Int) ^ n) (fun x => f x * g x)]

/-! ## El espectro de un cubo (P4.1(c)) -/

theorem flipAt_flipAt {n : Nat} (i : Fin n) (x : Assignment n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [flipAt]
  · simp [flipAt, hj]

/-- El `flipAt` en una coordenada libre preserva la pertenencia al cubo. -/
theorem inCube_flipAt_iff {n : Nat} {p : Pat n} {i : Fin n} (hfree : p i = none)
    (a : Assignment n) : inCube p (flipAt i a) = inCube p a := by
  cases h : inCube p a with
  | false =>
      cases h' : inCube p (flipAt i a) with
      | false => rfl
      | true =>
          have := inCube_flipAt hfree (flipAt i a) h'
          rw [flipAt_flipAt] at this
          rw [h] at this
          exact Bool.noConfusion this
  | true => exact inCube_flipAt hfree a h

/-- Reindexar una suma por la involución `flipAt i`. -/
theorem sumAll_flipAt : (n : Nat) → (i : Fin n) → (h : Assignment n → Int) →
    sumAll n (fun x => h (flipAt i x)) = sumAll n h
  | 0, i, h => i.elim0
  | n + 1, i, h => by
      rw [sumAll_succ, sumAll_succ]
      cases i using Fin.cases with
      | zero =>
          have hf : ∀ a : Assignment n,
              h (flipAt (0 : Fin (n + 1)) (consAssign false a)) = h (consAssign true a) := by
            intro a
            congr 1
            funext j
            cases j using Fin.cases with
            | zero => simp [flipAt]
            | succ k =>
                show flipAt (0 : Fin (n + 1)) (consAssign false a) k.succ
                  = consAssign true a k.succ
                rw [flipAt, if_neg (fun hh => Fin.succ_ne_zero k hh)]
                rfl
          have ht : ∀ a : Assignment n,
              h (flipAt (0 : Fin (n + 1)) (consAssign true a)) = h (consAssign false a) := by
            intro a
            congr 1
            funext j
            cases j using Fin.cases with
            | zero => simp [flipAt]
            | succ k =>
                show flipAt (0 : Fin (n + 1)) (consAssign true a) k.succ
                  = consAssign false a k.succ
                rw [flipAt, if_neg (fun hh => Fin.succ_ne_zero k hh)]
                rfl
          rw [sumAll_congr n (fun a => hf a), sumAll_congr n (fun a => ht a)]
          omega
      | succ k =>
          have hb : ∀ (b : Bool) (a : Assignment n),
              h (flipAt (k.succ : Fin (n + 1)) (consAssign b a))
                = h (consAssign b (flipAt k a)) := by
            intro b a
            congr 1
            funext j
            cases j using Fin.cases with
            | zero =>
                show flipAt (k.succ : Fin (n + 1)) (consAssign b a) 0
                  = consAssign b (flipAt k a) 0
                rw [flipAt, if_neg (fun hh => Fin.succ_ne_zero k hh.symm)]
                rfl
            | succ j' =>
                show flipAt (k.succ : Fin (n + 1)) (consAssign b a) j'.succ
                  = consAssign b (flipAt k a) j'.succ
                by_cases hj : j' = k
                · subst hj
                  simp [flipAt]
                · have h2 : ¬ (j'.succ = k.succ) := fun hh => hj (Fin.succ_inj.mp hh)
                  simp [flipAt, h2, hj]
          rw [sumAll_congr n (fun a => hb false a), sumAll_congr n (fun a => hb true a)]
          rw [sumAll_flipAt n k (fun a => h (consAssign false a)),
            sumAll_flipAt n k (fun a => h (consAssign true a))]

/-- Indicador de un cubo como función ℤ-valuada. -/
def cubeInd {n : Nat} (p : Pat n) : Assignment n → Int :=
  fun x => if inCube p x then 1 else 0

/-- **P4.1(c)**: el espectro de Fourier de un cubo se anula fuera de las coordenadas
fijadas: si `α` vale `true` en una coordenada libre de `p`, entonces `f̂(α) = 0`. -/
theorem walsh_cubeInd_vanishes {n : Nat} (p : Pat n) {α : Assignment n} {i : Fin n}
    (hp : p i = none) (hα : α i = true) : walsh n (cubeInd p) α = 0 := by
  have hg : ∀ x : Assignment n,
      sign α (flipAt i x) * cubeInd p (flipAt i x)
        = - (sign α x * cubeInd p x) := by
    intro x
    rw [sign_flipAt hα x]
    have hc : cubeInd p (flipAt i x) = cubeInd p x := by
      rw [cubeInd, cubeInd, inCube_flipAt_iff hp x]
    rw [hc]
    show (- sign α x) * cubeInd p x = - (sign α x * cubeInd p x)
    exact Int.neg_mul _ _
  have hflip : sumAll n (fun x => sign α (flipAt i x) * cubeInd p (flipAt i x))
      = sumAll n (fun x => sign α x * cubeInd p x) :=
    sumAll_flipAt n i (fun x => sign α x * cubeInd p x)
  have hneg : sumAll n (fun x => sign α (flipAt i x) * cubeInd p (flipAt i x))
      = - sumAll n (fun x => sign α x * cubeInd p x) := by
    rw [sumAll_congr n (fun x => hg x), sumAll_neg]
  show sumAll n (fun x => sign α x * cubeInd p x) = 0
  omega

end Riveros.SAT
