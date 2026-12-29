import Riveros.FourierSparsity

/-!
# P4.3 / P4.1(a) — Subespacios afines y Fourier (Teo. 3.4)

Fuente: O. Riveros, *Complejidad de representaciones de la Ecuación SAT* §3.1:

- **Prop. 3.1(a)**: `A(F) ≤ K(F)`, porque todo cubo es un subespacio afín;
- **Teo. 3.4 (Subespacio afín y Fourier)**: si `H ⊆ {0,1}^n` es un subespacio afín de
  dimensión `d`, entonces `H` es una ADSOP de una pieza y su espectro de Fourier tiene
  exactamente `2^{n−d}` coeficientes no nulos.

Se formaliza el teorema para **sistemas de filas linealmente independientes**: una
familia `r : Fin k → Assignment n` es independiente si la aplicación
«subconjunto `s : Fin k → Bool` ↦ suma de filas» `sumRows r s` es inyectiva. En ese caso
el sistema `dot (r j) x = b j` define un conjunto `H` con:

- `|H| = 2^{n−k}` (dimensión `d = n − k`),
- `f̂(α) ≠ 0 ⟺ α ∈ { sumRows r s }` (el espacio de filas tiene `2^k` elementos),
- `s(1_H) = 2^k = 2^{n−d}` y `f̂(sumRows r s) = ±2^{n−k}`.

Prueba: la identidad `2^k·[H](x) = Π_j (1 + ε_j χ_{r_j}(x))` y su **expansión en
caracteres** `Π_j (1 + ε_j χ_{r_j}(x)) = Σ_s ε_s χ_{sumRows r s}(x)`; la ortogonalidad
de caracteres (`orthogonality`) convierte la transformada en una suma sobre los `s` con
`sumRows r s = α`, donde la independencia deja a lo sumo un término.

Contenido:

- `vxor`, `sumAll_vxor`: suma módulo 2 y traslación de `sumAll`.
- `prodFin` (`Π` sobre `Fin k`) y `sumAll_prodFin` (expansión del producto).
- `eps`, `one_add_eps_sign`: identidad local de una ecuación.
- `linSys`, `sumRows`, `RowsIndep`, `epsProd`, `termFactor`, `sign_sumRows`.
- **`ind_mul_prodFin`**, **`walsh_ind_mul`** (colapso de la transformada a una suma sobre `s`).
- **`linSys_walsh_mul_value`** (`2^k·f̂(sumRows r s) = ±2^n`, i.e. `f̂ = ±2^{n−k}`),
  **`linSys_walsh_eq_zero`**.
- **`linSys_walsh_ne_zero_iff`**: `f̂(α) ≠ 0 ⟺ ∃ s, sumRows r s = α`.
- **`linSys_satCount`**: `|H| = 2^{n−k}`; **`fourierSparsity_linSys`**: `s(1_H) = 2^k`.
- **`affine_teo34`**: forma con la dimensión `d`.
- `LinEq`, `linSat`, `IsAffineSet`, **`cube_isAffineSet`**, `AdsopPieces`,
  **`adsopPieces_one`** (Teo. 3.4, pieza afín), **`adsopPieces_of_isDsop`** (Prop. 3.1(a)).
- Ejemplos: paridad (`k = 1`) y un sistema de dos filas, por `decide`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Suma módulo 2 de asignaciones -/

/-- Suma (xor) coordenada a coordenada. -/
def vxor {n : Nat} (a b : Assignment n) : Assignment n := fun i => a i ^^ b i

theorem vxor_zero_left {n : Nat} (a : Assignment n) : vxor (zeroA n) a = a := by
  funext i
  simp [vxor, zeroA]

theorem vxor_self {n : Nat} (a : Assignment n) : vxor a a = zeroA n := by
  funext i
  simp [vxor, zeroA]

theorem vxor_cancel_left {n : Nat} (e a b : Assignment n) (h : vxor e a = vxor e b) : a = b := by
  funext i
  have hi := congrFun h i
  simp only [vxor] at hi
  cases e i
  · simpa using hi
  · simpa using hi

/-- `isZeroA` sólo depende de la clase de `a ⊕ b`: trasladar ambos por `e` no la cambia. -/
theorem isZeroA_vxor_vxor {n : Nat} (e a b : Assignment n) :
    isZeroA (vxor (vxor e a) (vxor e b)) = isZeroA (vxor a b) := by
  have h : vxor (vxor e a) (vxor e b) = vxor a b := by
    funext i
    simp only [vxor]
    cases e i <;> cases a i <;> cases b i <;> decide
  rw [h]

/-- `a ⊕ consAssign b x = consAssign (a 0 ⊕ b) (tail a ⊕ x)`. -/
theorem vxor_consAssign {n : Nat} (a : Assignment (n + 1)) (b : Bool) (x : Assignment n) :
    vxor a (consAssign b x)
      = consAssign (a 0 ^^ b) (vxor (fun i => a i.succ) x) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- **Invariancia de `sumAll` por traslación**: `Σ_x h (a ⊕ x) = Σ_x h x`. -/
theorem sumAll_vxor (n : Nat) (h : Assignment n → Int) (a : Assignment n) :
    sumAll n (fun x => h (vxor a x)) = sumAll n h := by
  induction n with
  | zero =>
      have hall : ∀ x y : Assignment 0, x = y := fun x y => by
        funext i; exact i.elim0
      congr 1
      funext x
      rw [hall (vxor a x) x]
  | succ k ih =>
      rw [sumAll_succ, sumAll_succ]
      have hb : ∀ b : Bool,
          sumAll k (fun x => h (vxor a (consAssign b x)))
            = sumAll k (fun y => h (consAssign (a 0 ^^ b) y)) := by
        intro b
        have hfun : (fun x : Assignment k => h (vxor a (consAssign b x)))
            = fun x => (fun y => h (consAssign (a 0 ^^ b) y)) (vxor (fun i => a i.succ) x) := by
          funext x
          rw [vxor_consAssign]
        rw [hfun]
        exact ih (fun y => h (consAssign (a 0 ^^ b) y)) (fun i => a i.succ)
      rw [hb false, hb true]
      cases ha : a 0
      · simp only [Bool.false_xor]
      · simp only [Bool.true_xor, Bool.not_true, Bool.not_false]
        exact Int.add_comm _ _

/-- Puente indicador–recuento: `Σ_x [g x] = #SAT(g)` (en `ℤ`). -/
theorem sumAll_ind : (n : Nat) → (g : Assignment n → Bool) →
    sumAll n (fun x => if g x then (1 : Int) else 0) = (satCount n g : Int)
  | 0, g => by
      show (if g (fun i : Fin 0 => i.elim0) then (1 : Int) else 0) = (satCount 0 g : Int)
      have hsc : satCount 0 g = if g (fun i : Fin 0 => i.elim0) then 1 else 0 := by
        show ((allAssignments 0).filter g).length = _
        show (List.filter g [fun i : Fin 0 => i.elim0]).length = _
        cases h : g (fun i : Fin 0 => i.elim0)
        · rw [List.filter_cons_of_neg (by simp [h])]
          rfl
        · rw [List.filter_cons_of_pos (by simp [h])]
          rfl
      rw [hsc]
      cases h : g (fun i : Fin 0 => i.elim0) <;> simp
  | n + 1, g => by
      rw [sumAll_succ, satCount_succ, Int.natCast_add]
      congr 1
      · exact sumAll_ind n (fun a => g (consAssign false a))
      · exact sumAll_ind n (fun a => g (consAssign true a))

/-- **Fubini** para `sumAll` de aridades distintas: `Σ_x Σ_s f x s = Σ_s Σ_x f x s`. -/
theorem sumAll_fubini : (n m : Nat) → (f : Assignment n → Assignment m → Int) →
    sumAll n (fun x => sumAll m (fun s => f x s))
      = sumAll m (fun s => sumAll n (fun x => f x s))
  | 0, m, f => rfl
  | n + 1, m, f => by
      have hR : (fun s : Assignment m => sumAll (n + 1) (fun x => f x s))
          = fun s => sumAll n (fun x => f (consAssign false x) s)
              + sumAll n (fun x => f (consAssign true x) s) := by
        funext s
        exact sumAll_succ n (fun x => f x s)
      rw [hR]
      rw [sumAll_succ n (fun x => sumAll m (fun s => f x s)),
        sumAll_fubini n m (fun x s => f (consAssign false x) s),
        sumAll_fubini n m (fun x s => f (consAssign true x) s)]
      exact (sumAll_add m _ _).symm

/-- `isZeroA` de una suma: `isZeroA (a ⊕ b) = true ↔ a = b`. -/
theorem isZeroA_vxor {n : Nat} (a b : Assignment n) :
    isZeroA (vxor a b) = true ↔ a = b :=
  isZeroA_xor a b

/-! ## Producto sobre `Fin k` -/

/-- Producto de una familia `ℤ`-valuada sobre `Fin k`. -/
def prodFin : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 1
  | k + 1, f => f 0 * prodFin k (fun i => f i.succ)

theorem prodFin_succ (k : Nat) (f : Fin (k + 1) → Int) :
    prodFin (k + 1) f = f 0 * prodFin k (fun i => f i.succ) := rfl

theorem prodFin_congr : (k : Nat) → {f g : Fin k → Int} → (∀ j, f j = g j) →
    prodFin k f = prodFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      show f 0 * prodFin k (fun i => f i.succ) = g 0 * prodFin k (fun i => g i.succ)
      rw [h 0, prodFin_congr k (fun i => h i.succ)]

/-- Un factor constante sale del producto: `Π_j (c · f j) = c^k · Π_j f j`. -/
theorem prodFin_const_mul : (k : Nat) → (c : Int) → (f : Fin k → Int) →
    prodFin k (fun j => c * f j) = c ^ k * prodFin k f
  | 0, c, f => by
      show (1 : Int) = c ^ 0 * 1
      rw [Int.pow_zero, Int.one_mul]
  | k + 1, c, f => by
      show c * f 0 * prodFin k (fun i => c * f i.succ)
          = c ^ (k + 1) * (f 0 * prodFin k (fun i => f i.succ))
      rw [prodFin_const_mul k c (fun i => f i.succ), Int.pow_succ]
      rw [Int.mul_assoc, ← Int.mul_assoc c (f 0)]
      ac_rfl

/-- Producto de indicadores: `Π_j [P j] = [∀ j, P j]`. -/
theorem prodFin_ind : (k : Nat) → (f : Fin k → Int) → (P : Fin k → Bool) →
    (∀ j, f j = if P j then (1 : Int) else 0) →
    prodFin k f = if allFin k P then (1 : Int) else 0
  | 0, f, P, _ => rfl
  | k + 1, f, P, h => by
      show f 0 * prodFin k (fun i => f i.succ)
          = if allFin (k + 1) P then (1 : Int) else 0
      rw [h 0, prodFin_ind k (fun i => f i.succ) (fun i => P i.succ) (fun i => h i.succ)]
      show (if P 0 then (1 : Int) else 0) * (if allFin k (fun i => P i.succ) then 1 else 0)
          = if (P 0 && allFin k (fun i => P i.succ)) then (1 : Int) else 0
      cases P 0 <;> cases allFin k (fun i => P i.succ) <;> simp

/-- Producto de unos: `Π_j 1 = 1`. -/
theorem prodFin_one : (k : Nat) → prodFin k (fun _ : Fin k => (1 : Int)) = 1
  | 0 => rfl
  | k + 1 => by
      show (1 : Int) * prodFin k (fun _ => 1) = 1
      rw [prodFin_one k, Int.mul_one]

theorem prodFin_ne_zero : (k : Nat) → {f : Fin k → Int} → (∀ j, f j ≠ 0) →
    prodFin k f ≠ 0
  | 0, f, _ => by
      show (1 : Int) ≠ 0
      decide
  | k + 1, f, h => by
      show f 0 * prodFin k (fun i => f i.succ) ≠ 0
      exact Int.mul_ne_zero (h 0) (prodFin_ne_zero k (fun i => h i.succ))

/-- **Expansión del producto**: `Σ_s Π_j (if s j then a j else 1) = Π_j (1 + a j)`. -/
theorem sumAll_prodFin (k : Nat) (a : Fin k → Int) :
    sumAll k (fun s => prodFin k (fun j => if s j then a j else 1))
      = prodFin k (fun j => 1 + a j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [sumAll_succ]
      have hb : ∀ b : Bool,
          sumAll k (fun s : Assignment k =>
              prodFin (k + 1) (fun j => if (consAssign b s) j then a j else 1))
            = (if b then a 0 else 1) * prodFin k (fun j => 1 + a j.succ) := by
        intro b
        have hfun : (fun s : Assignment k =>
              prodFin (k + 1) (fun j => if (consAssign b s) j then a j else 1))
            = fun s => (if b then a 0 else 1)
                * prodFin k (fun j => if s j then a j.succ else 1) := by
          funext s
          show (if (consAssign b s) 0 then a 0 else 1)
              * prodFin k (fun i => if (consAssign b s) i.succ then a i.succ else 1) = _
          have h2 : (fun i : Fin k => if (consAssign b s) i.succ then a i.succ else 1)
              = fun i => if s i then a i.succ else 1 := by
            funext i
            show (if s i then a i.succ else 1) = (if s i then a i.succ else 1)
            rfl
          rw [h2]
          rfl
        rw [hfun, sumAll_mul_left k (if b then a 0 else 1)
          (fun s => prodFin k (fun j => if s j then a j.succ else 1)), ih (fun j => a j.succ)]
      rw [hb false, hb true]
      show (1 : Int) * prodFin k (fun j => 1 + a j.succ)
          + a 0 * prodFin k (fun j => 1 + a j.succ)
        = (1 + a 0) * prodFin k (fun j => 1 + a j.succ)
      rw [Int.add_mul, Int.one_mul]

/-! ## La identidad local de una ecuación -/

/-- Signo de una ecuación: `ε c = (−1)^c` en `ℤ`. -/
def eps (c : Bool) : Int := if c then (-1 : Int) else 1

theorem eps_ne_zero (c : Bool) : eps c ≠ 0 := by
  cases c <;> decide

/-- **Identidad local**: `1 + ε c · χ_r(x) = 2 · [r·x = c]`. -/
theorem one_add_eps_sign {n : Nat} (r : Assignment n) (c : Bool) (x : Assignment n) :
    (1 : Int) + eps c * sign r x = 2 * (if (dot n r x == c) then (1 : Int) else 0) := by
  cases hd : dot n r x <;> cases hc : c <;> simp [eps, sign, hd, hc]

/-! ## Sistemas lineales y suma de filas -/

/-- El sistema `dot (r j) x = b j` (sobre `𝔽₂`) se cumple en `x`. -/
def linSys {n : Nat} {k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (x : Assignment n) : Bool :=
  allFin k (fun j => (dot n (r j) x == b j))

theorem linSys_eq_true {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (x : Assignment n) :
    linSys r b x = true ↔ ∀ j, dot n (r j) x = b j := by
  rw [linSys, allFin_eq_true]
  exact ⟨fun h j => beq_iff_eq.mp (h j), fun h j => beq_iff_eq.mpr (h j)⟩

/-- Máscara de un vector por un bit: `c ∧ v`. -/
def maskV {n : Nat} (c : Bool) (v : Assignment n) : Assignment n := fun i => c && v i

theorem maskV_false {n : Nat} (v : Assignment n) : maskV false v = zeroA n := rfl

theorem maskV_true {n : Nat} (v : Assignment n) : maskV true v = v := by
  funext i
  rfl

/-- Paso booleano de la máscara: `((c∧a)∧b) ⊕ (c∧D) = c ∧ ((a∧b) ⊕ D)`. -/
theorem bool_mask_step (c a b D : Bool) :
    (((c && a) && b) ^^ (c && D)) = (c && ((a && b) ^^ D)) := by
  cases c <;> cases a <;> cases b <;> cases D <;> decide

theorem dot_maskV : (n : Nat) → (c : Bool) → (v x : Assignment n) →
    dot n (maskV c v) x = (c && dot n v x)
  | 0, c, v, x => by
      cases c <;> rfl
  | k + 1, c, v, x => by
      have h1 : dot k (maskV c (fun i => v i.succ)) (fun i => x i.succ)
          = (c && dot k (fun i => v i.succ) (fun i => x i.succ)) :=
        dot_maskV k c (fun i => v i.succ) (fun i => x i.succ)
      show (((c && v 0) && x 0) ^^ dot k (maskV c (fun i => v i.succ)) (fun i => x i.succ))
          = (c && ((v 0 && x 0) ^^ dot k (fun i => v i.succ) (fun i => x i.succ)))
      rw [h1]
      exact bool_mask_step c (v 0) (x 0) (dot k (fun i => v i.succ) (fun i => x i.succ))

/-- El carácter de una máscara: `χ_{maskV c v}(x) = if c then χ_v(x) else 1`. -/
theorem sign_maskV {n : Nat} (c : Bool) (v x : Assignment n) :
    sign (maskV c v) x = if c then sign v x else 1 := by
  rw [sign, sign, dot_maskV]
  cases c <;> simp

/-- Producto de dos caracteres = carácter de la suma. -/
theorem sign_vxor {n : Nat} (a b x : Assignment n) :
    sign (vxor a b) x = sign a x * sign b x :=
  (sign_mul a b x).symm

/-- **Suma de filas** (recursión sobre el número de filas). -/
def sumRowsAux {n : Nat} : (k : Nat) → (Fin k → Assignment n) → Assignment k → Assignment n
  | 0, _, _ => zeroA n
  | k + 1, r, s =>
      vxor (maskV (s 0) (r 0)) (sumRowsAux k (fun i => r i.succ) (fun i => s i.succ))

/-- **Suma de filas**: `sumRows r s` es la suma módulo 2 de las filas indicadas por `s`. -/
def sumRows {n : Nat} {k : Nat} (r : Fin k → Assignment n) (s : Assignment k) : Assignment n :=
  sumRowsAux k r s

theorem sumRows_nil {n : Nat} (r : Fin 0 → Assignment n) (s : Assignment 0) :
    sumRows r s = zeroA n := rfl

theorem sumRows_step {n : Nat} {k : Nat} (r : Fin (k + 1) → Assignment n) (s : Assignment (k + 1)) :
    sumRows r s
      = vxor (maskV (s 0) (r 0)) (sumRows (fun i => r i.succ) (fun i => s i.succ)) := rfl

theorem sumRows_cons_false {n k : Nat} (r : Fin (k + 1) → Assignment n) (s : Assignment k) :
    sumRows r (consAssign false s) = sumRows (fun i => r i.succ) s := by
  rw [sumRows_step]
  have htail : (fun i : Fin k => consAssign false s i.succ) = s := by
    funext i
    simp
  rw [htail]
  simp [maskV_false, vxor_zero_left]

theorem sumRows_cons_true {n k : Nat} (r : Fin (k + 1) → Assignment n) (s : Assignment k) :
    sumRows r (consAssign true s) = vxor (r 0) (sumRows (fun i => r i.succ) s) := by
  rw [sumRows_step]
  have htail : (fun i : Fin k => consAssign true s i.succ) = s := by
    funext i
    simp
  rw [htail]
  simp [maskV_true]

/-- **Independencia lineal** de las filas: la aplicación `s ↦ sumRows r s` es inyectiva. -/
def RowsIndep {n k : Nat} (r : Fin k → Assignment n) : Prop :=
  ∀ s t : Assignment k, sumRows r s = sumRows r t → s = t

theorem sumRows_zero {n : Nat} : (k : Nat) → (r : Fin k → Assignment n) →
    sumRows r (zeroA k) = zeroA n
  | 0, r => rfl
  | k + 1, r => by
      rw [sumRows_step]
      have htail : (fun i : Fin k => (zeroA (k + 1)) i.succ) = zeroA k := rfl
      rw [htail, sumRows_zero k (fun i => r i.succ)]
      rfl

/-- El carácter de una suma de filas es el producto de los caracteres. -/
theorem sign_sumRows {n : Nat} : (k : Nat) → (r : Fin k → Assignment n) →
    (s : Assignment k) → (x : Assignment n) →
    sign (sumRows r s) x = prodFin k (fun j => if s j then sign (r j) x else 1)
  | 0, r, s, x => by
      show sign (zeroA n) x = (1 : Int)
      exact sign_zero_left x
  | k + 1, r, s, x => by
      rw [prodFin_succ, sumRows_step, sign_vxor, sign_maskV]
      rw [sign_sumRows k (fun i => r i.succ) (fun i => s i.succ) x]

/-! ## La expansión del indicador del sistema -/

/-- Producto de los signos de las ecuaciones elegidas por `s`. -/
def epsProd {k : Nat} (b : Fin k → Bool) (s : Assignment k) : Int :=
  prodFin k (fun j => if s j then eps (b j) else 1)

theorem epsProd_ne_zero {k : Nat} (b : Fin k → Bool) (s : Assignment k) :
    epsProd b s ≠ 0 := by
  apply prodFin_ne_zero
  intro j
  cases h : s j with
  | false =>
      show (1 : Int) ≠ 0
      decide
  | true =>
      exact eps_ne_zero (b j)

/-- Identidad de separación de un `if`:
`(if c then a·b else 1) = (if c then a else 1)·(if c then b else 1)`. -/
theorem ite_mul_split (c : Bool) (a b : Int) :
    (if c then a * b else 1) = (if c then a else 1) * (if c then b else 1) := by
  cases c <;> simp

/-- Separación de factores: `Π_j [s_j]·(ε_j χ_j) = (Π_j [s_j] ε_j)·(Π_j [s_j] χ_j)`. -/
theorem termFactor {n : Nat} : (k : Nat) → (r : Fin k → Assignment n) → (b : Fin k → Bool) →
    (s : Assignment k) → (x : Assignment n) →
    prodFin k (fun j => if s j then eps (b j) * sign (r j) x else 1)
      = epsProd b s * prodFin k (fun j => if s j then sign (r j) x else 1)
  | 0, r, b, s, x => rfl
  | k + 1, r, b, s, x => by
      have ih := termFactor k (fun i => r i.succ) (fun i => b i.succ)
        (fun i => s i.succ) x
      rw [prodFin_succ k, prodFin_succ k]
      show (if s 0 then eps (b 0) * sign (r 0) x else 1)
            * prodFin k (fun j => if s j.succ then eps (b j.succ) * sign (r j.succ) x else 1)
          = epsProd b s
            * ((if s 0 then sign (r 0) x else 1)
                * prodFin k (fun j => if s j.succ then sign (r j.succ) x else 1))
      rw [ih, show epsProd b s = (if s 0 then eps (b 0) else 1)
            * epsProd (fun i => b i.succ) (fun i => s i.succ) from rfl]
      rw [ite_mul_split (s 0) (eps (b 0)) (sign (r 0) x)]
      ac_rfl

/-- **Identidad del indicador**: `2^k · [linSys r b](x) = Π_j (1 + ε_j χ_{r_j}(x))`. -/
theorem ind_mul_prodFin {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (x : Assignment n) :
    (2 : Int) ^ k * (if linSys r b x then (1 : Int) else 0)
      = prodFin k (fun j => 1 + eps (b j) * sign (r j) x) := by
  have hfun : (fun j : Fin k => 1 + eps (b j) * sign (r j) x)
      = fun j => 2 * (if (dot n (r j) x == b j) then (1 : Int) else 0) := by
    funext j
    exact one_add_eps_sign (r j) (b j) x
  rw [hfun, prodFin_const_mul k (2 : Int)
    (fun j => if (dot n (r j) x == b j) then (1 : Int) else 0)]
  congr 1
  exact (prodFin_ind k (fun j => if (dot n (r j) x == b j) then (1 : Int) else 0)
    (fun j => dot n (r j) x == b j) (fun _ => rfl)).symm

/-- **Desarrollo en caracteres**: la identidad anterior, expandida con `sumAll_prodFin`. -/
theorem ind_mul_sumAll {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (x : Assignment n) :
    (2 : Int) ^ k * (if linSys r b x then (1 : Int) else 0)
      = sumAll k (fun s => prodFin k (fun j => if s j then eps (b j) * sign (r j) x else 1)) := by
  rw [ind_mul_prodFin]
  exact (sumAll_prodFin k (fun j => eps (b j) * sign (r j) x)).symm

/-! ## Transformada de un carácter y de la identidad expandida -/

/-- Transformada de un carácter: `Σ_x χ_β(x)·χ_α(x) = 2^n·[α = β]`. -/
theorem walsh_sign {n : Nat} (α β : Assignment n) :
    walsh n (fun x => sign α x) β
      = if isZeroA (vxor α β) then (2 : Int) ^ n else 0 := by
  rw [walsh]
  have hcongr : (fun x : Assignment n => sign β x * sign α x)
      = fun x => sign α x * sign β x := by
    funext x
    exact Int.mul_comm _ _
  rw [hcongr]
  exact orthogonality n α β

theorem walsh_mul_left (n : Nat) (c : Int) (f : Assignment n → Int) (β : Assignment n) :
    walsh n (fun x => c * f x) β = c * walsh n f β := by
  rw [walsh, walsh]
  have hfun : (fun x : Assignment n => sign β x * (c * f x))
      = fun x => c * (sign β x * f x) := by
    funext x
    ac_rfl
  rw [hfun]
  exact sumAll_mul_left n c (fun x => sign β x * f x)

theorem walsh_add' (n : Nat) (f g : Assignment n → Int) (β : Assignment n) :
    walsh n (fun x => f x + g x) β = walsh n f β + walsh n g β := by
  rw [walsh, walsh, walsh, ← sumAll_add]
  apply sumAll_congr
  intro x
  rw [Int.mul_add]

/-- **Colapso de la transformada**: `2^k · f̂(α)` es la suma sobre los `s` con
`sumRows r s = α`, con peso `±2^n`. -/
theorem walsh_ind_mul {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (α : Assignment n) :
    (2 : Int) ^ k * walsh n (fun x => if linSys r b x then (1 : Int) else 0) α
      = sumAll k (fun s => if isZeroA (vxor α (sumRows r s)) then epsProd b s * 2 ^ n else 0) := by
  -- (1) meter `2^k` dentro de la transformada
  have step1 : (2 : Int) ^ k * walsh n (fun x => if linSys r b x then (1 : Int) else 0) α
      = sumAll n (fun x => sign α x * prodFin k (fun j => 1 + eps (b j) * sign (r j) x)) := by
    rw [walsh, ← sumAll_mul_left n ((2 : Int) ^ k)
      (fun x => sign α x * (if linSys r b x then (1 : Int) else 0))]
    apply sumAll_congr
    intro x
    rw [← ind_mul_prodFin r b x]
    ac_rfl
  rw [step1]
  -- (2) expandir el producto con `sumAll_prodFin`
  have step2 : sumAll n (fun x => sign α x * prodFin k (fun j => 1 + eps (b j) * sign (r j) x))
      = sumAll n (fun x => sumAll k (fun s =>
          sign α x * prodFin k (fun j => if s j then eps (b j) * sign (r j) x else 1))) := by
    apply sumAll_congr
    intro x
    rw [← sumAll_prodFin k (fun j => eps (b j) * sign (r j) x)]
    exact (sumAll_mul_left k (sign α x)
      (fun s => prodFin k (fun j => if s j then eps (b j) * sign (r j) x else 1))).symm
  rw [step2]
  -- (3) Fubini
  rw [sumAll_fubini n k (fun x s =>
      sign α x * prodFin k (fun j => if s j then eps (b j) * sign (r j) x else 1))]
  -- (4) cada término: `epsProd · χ_{sumRows}`
  apply sumAll_congr
  intro s
  have hterm : ∀ x : Assignment n,
      sign α x * prodFin k (fun j => if s j then eps (b j) * sign (r j) x else 1)
        = epsProd b s * (sign α x * sign (sumRows r s) x) := by
    intro x
    rw [termFactor k r b s x, sign_sumRows k r s x]
    ac_rfl
  rw [sumAll_congr n (fun x => hterm x)]
  rw [sumAll_mul_left n (epsProd b s) (fun x => sign α x * sign (sumRows r s) x)]
  rw [orthogonality n α (sumRows r s)]
  -- el `if` de la ortogonalidad y el de la derecha coinciden
  rw [show isZeroA (fun i => α i ^^ sumRows r s i) = isZeroA (vxor α (sumRows r s)) from rfl]
  by_cases hz : isZeroA (vxor α (sumRows r s)) = true
  · rw [if_pos hz, if_pos hz]
  · rw [if_neg hz, if_neg hz, Int.mul_zero]

/-! ## Consecuencias: valor en el espacio de filas, ceros fuera, recuento -/

/-- **Valor en el espacio de filas**: si las filas son independientes,
`2^k · f̂(sumRows r s) = ε_s · 2^n`. -/
theorem linSys_walsh_mul_value {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (h : RowsIndep r) (s : Assignment k) :
    (2 : Int) ^ k * walsh n (fun x => if linSys r b x then (1 : Int) else 0) (sumRows r s)
      = epsProd b s * 2 ^ n := by
  rw [walsh_ind_mul]
  have hfun : (fun t : Assignment k =>
        if isZeroA (vxor (sumRows r s) (sumRows r t)) then epsProd b t * 2 ^ n else 0)
      = fun t => if isZeroA (fun i => t i ^^ s i) then epsProd b s * 2 ^ n else 0 := by
    funext t
    have hz : isZeroA (vxor (sumRows r s) (sumRows r t)) = isZeroA (fun i => t i ^^ s i) := by
      apply bool_eq_of_iff
      rw [isZeroA_vxor, isZeroA_xor]
      constructor
      · intro heq
        exact (h s t heq).symm
      · intro hts
        rw [hts]
    rw [hz]
    by_cases h1 : isZeroA (fun i => t i ^^ s i) = true
    · rw [if_pos h1, if_pos h1]
      have hts : t = s := (isZeroA_xor t s).mp h1
      rw [hts]
    · rw [if_neg h1, if_neg h1]
  rw [hfun]
  exact sumAll_single k s (epsProd b s * 2 ^ n)

/-- **Ceros fuera del espacio de filas**: si `α` no es una suma de filas, `f̂(α) = 0`. -/
theorem linSys_walsh_eq_zero {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (α : Assignment n) (hne : ∀ s : Assignment k, sumRows r s ≠ α) :
    walsh n (fun x => if linSys r b x then (1 : Int) else 0) α = 0 := by
  have hmul := walsh_ind_mul r b α
  have hzero : sumAll k (fun s =>
        if isZeroA (vxor α (sumRows r s)) then epsProd b s * 2 ^ n else 0) = 0 := by
    have hfun : (fun s : Assignment k =>
          if isZeroA (vxor α (sumRows r s)) then epsProd b s * 2 ^ n else 0)
        = fun _ => (0 : Int) := by
      funext s
      have hz : isZeroA (vxor α (sumRows r s)) = false := by
        cases hb : isZeroA (vxor α (sumRows r s)) with
        | false => rfl
        | true =>
            exfalso
            exact hne s ((isZeroA_vxor α (sumRows r s)).mp hb).symm
      rw [hz]
      rfl
    rw [hfun, sumAll_zero]
  rw [hzero] at hmul
  have h2k : (2 : Int) ^ k ≠ 0 := Int.pow_ne_zero (by decide)
  exact Int.eq_of_mul_eq_mul_left h2k (hmul.trans (Int.mul_zero ((2 : Int) ^ k)).symm)

/-- **Soporte de Fourier**: `f̂(α) ≠ 0` sii `α` es una suma de filas. -/
theorem linSys_walsh_ne_zero_iff {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (h : RowsIndep r) (α : Assignment n) :
    walsh n (fun x => if linSys r b x then (1 : Int) else 0) α ≠ 0
      ↔ ∃ s : Assignment k, sumRows r s = α := by
  constructor
  · intro hne
    apply Classical.byContradiction
    intro hno
    exact hne (linSys_walsh_eq_zero r b α (fun s hs => hno ⟨s, hs⟩))
  · rintro ⟨s, rfl⟩
    have hmul := linSys_walsh_mul_value r b h s
    intro hw
    rw [hw, Int.mul_zero] at hmul
    have h1 : epsProd b s * 2 ^ n ≠ 0 :=
      Int.mul_ne_zero (epsProd_ne_zero b s) (Int.pow_ne_zero (by decide))
    exact h1 hmul.symm

/-- Pertenencia (booleana) al espacio de filas: `α` es una suma de filas. -/
def inRows {n : Nat} : (k : Nat) → (Fin k → Assignment n) → Assignment n → Bool
  | 0, _, α => isZeroA α
  | k + 1, r, α =>
      inRows k (fun i => r i.succ) α || inRows k (fun i => r i.succ) (vxor (r 0) α)

theorem vxor_invol {n : Nat} (e a : Assignment n) : vxor e (vxor e a) = a := by
  funext i
  simp only [vxor]
  cases e i <;> cases a i <;> decide

theorem inRows_eq_true {n : Nat} : (k : Nat) → (r : Fin k → Assignment n) → (α : Assignment n) →
    inRows k r α = true ↔ ∃ s : Assignment k, sumRows r s = α
  | 0, r, α => by
      show isZeroA α = true ↔ ∃ s : Assignment 0, sumRows r s = α
      constructor
      · intro h
        exact ⟨zeroA 0, by rw [sumRows_zero]; exact ((isZeroA_iff α).mp h).symm⟩
      · rintro ⟨s, hs⟩
        have hs0 : s = zeroA 0 := by
          funext i
          exact i.elim0
        rw [hs0, sumRows_zero] at hs
        exact (isZeroA_iff α).mpr hs.symm
  | k + 1, r, α => by
      show (inRows k (fun i => r i.succ) α
          || inRows k (fun i => r i.succ) (vxor (r 0) α)) = true ↔ _
      rw [Bool.or_eq_true, inRows_eq_true k (fun i => r i.succ) α,
        inRows_eq_true k (fun i => r i.succ) (vxor (r 0) α)]
      constructor
      · rintro (h | h)
        · obtain ⟨s, hs⟩ := h
          exact ⟨consAssign false s, by rw [sumRows_cons_false]; exact hs⟩
        · obtain ⟨s, hs⟩ := h
          refine ⟨consAssign true s, ?_⟩
          rw [sumRows_cons_true, hs, vxor_invol]
      · rintro ⟨s, hs⟩
        have heta : consAssign (s 0) (fun i => s i.succ) = s := consAssign_eta s
        cases h0 : s 0 with
        | false =>
            apply Or.inl
            refine ⟨fun i => s i.succ, ?_⟩
            have hh : consAssign false (fun i => s i.succ) = s := by
              rw [← h0]; exact heta
            rw [← hh, sumRows_cons_false] at hs
            exact hs
        | true =>
            apply Or.inr
            refine ⟨fun i => s i.succ, ?_⟩
            have hh : consAssign true (fun i => s i.succ) = s := by
              rw [← h0]; exact heta
            rw [← hh, sumRows_cons_true] at hs
            rw [← hs, vxor_invol]

/-- **`k ≤ n`**: la independencia de las filas fuerza `k ≤ n`. -/
theorem rowsIndep_k_le_n {n k : Nat} {r : Fin k → Assignment n} (h : RowsIndep r) : k ≤ n := by
  have hnod : ((allAssignments k).map (sumRows r)).Nodup :=
    nodup_map_of_inj_on (sumRows r) (allAssignments k) (nodup_allAssignments k)
      (fun a _ b _ hab => h a b hab)
  have hsub : ∀ a ∈ (allAssignments k).map (sumRows r), a ∈ allAssignments n := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨s, _, rfl⟩ := ha
    exact mem_allAssignments n _
  have hle := length_le_of_nodup_subset _ _ hnod hsub
  rw [List.length_map, length_allAssignments, length_allAssignments] at hle
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

/-- La transformada del indicador en `zeroA`: `f̂(0) = |H|`. -/
theorem walsh_ind_zero {n : Nat} {g : Assignment n → Bool} :
    walsh n (fun x => if g x then (1 : Int) else 0) (zeroA n) = (satCount n g : Int) := by
  rw [walsh]
  have h1 : (fun x : Assignment n => sign (zeroA n) x * (if g x then (1 : Int) else 0))
      = fun x => if g x then (1 : Int) else 0 := by
    funext x
    rw [show sign (zeroA n) x = (1 : Int) from sign_zero_left x]
    exact Int.one_mul _
  rw [h1]
  exact sumAll_ind n g

/-- **Recuento**: `2^k · |H| = 2^n`. -/
theorem linSys_two_pow_mul_satCount {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (h : RowsIndep r) :
    (2 : Int) ^ k * (satCount n (linSys r b) : Int) = 2 ^ n := by
  have hstep := walsh_ind_mul r b (zeroA n)
  rw [walsh_ind_zero] at hstep
  rw [hstep]
  have hfun : (fun s : Assignment k =>
        if isZeroA (vxor (zeroA n) (sumRows r s)) then epsProd b s * 2 ^ n else 0)
      = fun s => if isZeroA (fun i => s i ^^ zeroA k i) then epsProd b (zeroA k) * 2 ^ n else 0 := by
    funext s
    have hz : isZeroA (vxor (zeroA n) (sumRows r s)) = isZeroA (fun i => s i ^^ zeroA k i) := by
      apply bool_eq_of_iff
      rw [isZeroA_vxor, isZeroA_xor]
      constructor
      · intro heq
        have h2 : sumRows r s = sumRows r (zeroA k) := by
          rw [← heq, sumRows_zero]
        exact h s (zeroA k) h2
      · intro hs0
        rw [hs0]
        exact (sumRows_zero k r).symm
    rw [hz]
    by_cases h1 : isZeroA (fun i => s i ^^ zeroA k i) = true
    · rw [if_pos h1, if_pos h1]
      have hs : s = zeroA k := (isZeroA_xor s (zeroA k)).mp h1
      rw [hs]
    · rw [if_neg h1, if_neg h1]
  rw [hfun]
  rw [sumAll_single k (zeroA k) (epsProd b (zeroA k) * 2 ^ n)]
  have h1 : epsProd b (zeroA k) = 1 := prodFin_one k
  rw [h1, Int.one_mul]

/-- **Recuento (forma `Nat`)**: `|H| = 2^{n−k}`. -/
theorem linSys_satCount {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (h : RowsIndep r) :
    satCount n (linSys r b) = 2 ^ (n - k) := by
  have hk := rowsIndep_k_le_n h
  have hmul := linSys_two_pow_mul_satCount r b h
  have hnat : 2 ^ k * satCount n (linSys r b) = 2 ^ n := by
    have h1 : ((2 ^ k * satCount n (linSys r b) : Nat) : Int) = ((2 ^ n : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]
      exact hmul
    exact Int.natCast_inj.mp h1
  have h2 : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [h2] at hnat
  exact Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) hnat

/-- **Dispersión de Fourier del sistema**: `s(1_H) = 2^k`. -/
theorem fourierSparsity_linSys {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (h : RowsIndep r) :
    fourierSparsity n (fun x => if linSys r b x then (1 : Int) else 0) = 2 ^ k := by
  show ((allAssignments n).filter (fun α => decide
      (walsh n (fun x => if linSys r b x then (1 : Int) else 0) α ≠ 0))).length = 2 ^ k
  have hcongr : (fun α : Assignment n => decide
        (walsh n (fun x => if linSys r b x then (1 : Int) else 0) α ≠ 0))
      = fun α => inRows k r α := by
    funext α
    apply bool_eq_of_iff
    rw [decide_eq_true_iff, inRows_eq_true k r α]
    exact linSys_walsh_ne_zero_iff r b h α
  rw [hcongr]
  have hup : ((allAssignments n).filter (inRows k r)).length
      ≤ ((allAssignments k).map (sumRows r)).length := by
    apply length_le_of_nodup_subset
    · exact List.Pairwise.filter _ (nodup_allAssignments n)
    · intro α hα
      rw [List.mem_filter] at hα
      have h1 : inRows k r α = true := hα.2
      rw [inRows_eq_true k r α] at h1
      obtain ⟨s, rfl⟩ := h1
      exact List.mem_map.mpr ⟨s, mem_allAssignments k s, rfl⟩
  have hdown : ((allAssignments k).map (sumRows r)).length
      ≤ ((allAssignments n).filter (inRows k r)).length := by
    apply length_le_of_nodup_subset
    · exact nodup_map_of_inj_on (sumRows r) (allAssignments k) (nodup_allAssignments k)
        (fun a _ b _ hab => h a b hab)
    · intro α hα
      rw [List.mem_map] at hα
      obtain ⟨s, _, rfl⟩ := hα
      rw [List.mem_filter]
      exact ⟨mem_allAssignments n _, (inRows_eq_true k r _).mpr ⟨s, rfl⟩⟩
  have heq := Nat.le_antisymm hup hdown
  rw [heq, List.length_map, length_allAssignments]

/-- **Teo. 3.4 (subespacio afín y Fourier), forma con la dimensión**: si `n = d + k` y las
filas son independientes, `|H| = 2^d` y `H` tiene exactamente `2^{n−d}` coeficientes de
Fourier no nulos. -/
theorem affine_teo34 {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (h : RowsIndep r) (d : Nat) (hd : n = d + k) :
    satCount n (linSys r b) = 2 ^ d
      ∧ fourierSparsity n (fun x => if linSys r b x then (1 : Int) else 0) = 2 ^ (n - d) := by
  have hsat := linSys_satCount r b h
  have hsp := fourierSparsity_linSys r b h
  have hnk : n - k = d := by omega
  have hnd : n - d = k := by omega
  rw [hsat, hnk, hsp, hnd]
  exact ⟨rfl, rfl⟩

/-! ## P4.1(a): conjuntos afines por listas de ecuaciones y cubos -/

/-- Ecuación lineal sobre `𝔽₂ⁿ`: vector de coeficientes y término independiente. -/
abbrev LinEq (n : Nat) := Assignment n × Bool

/-- La ecuación `(w, C)` se cumple en `x`. -/
def linEqHolds {n : Nat} (e : LinEq n) (x : Assignment n) : Bool :=
  (dot n e.1 x == e.2)

/-- El sistema representado por una lista de ecuaciones se cumple en `x`. -/
def linSat {n : Nat} (L : List (LinEq n)) (x : Assignment n) : Bool :=
  L.all (fun e => linEqHolds e x)

/-- **Conjunto afín**: el conjunto de soluciones de un sistema lineal sobre `𝔽₂ⁿ`. -/
def IsAffineSet {n : Nat} (g : Assignment n → Bool) : Prop :=
  ∃ L : List (LinEq n), ∀ x, g x = linSat L x

/-- Sistema de un patrón: fija a `c` las coordenadas que `p` fija. -/
def cubeSys {n : Nat} (p : Pat n) : List (LinEq n) :=
  ((List.finRange n).filter (fun i => (p i).isSome)).map
    (fun i => (unitVec i, (p i).getD false))

theorem dot_unitVec_left {n : Nat} (i : Fin n) (x : Assignment n) :
    dot n (unitVec i) x = x i := by
  rw [dot_comm n (unitVec i) x]
  exact dot_unitVec n x i

/-- **El sistema de un patrón es el cubo**: `linSat (cubeSys p) x = inCube p x`. -/
theorem cubeSys_linSat {n : Nat} (p : Pat n) (x : Assignment n) :
    linSat (cubeSys p) x = inCube p x := by
  apply bool_eq_of_iff
  rw [linSat, List.all_eq_true, inCube_eq_true]
  constructor
  · intro h i b hb
    have his : (p i).isSome = true := by rw [hb]; rfl
    have hmem : i ∈ (List.finRange n).filter (fun i => (p i).isSome) :=
      List.mem_filter.mpr ⟨List.mem_finRange i, his⟩
    have h1 := h _ (List.mem_map.mpr ⟨i, hmem, rfl⟩)
    rw [linEqHolds] at h1
    rw [hb] at h1
    rw [dot_unitVec_left] at h1
    exact beq_iff_eq.mp h1
  · intro h e he
    rw [cubeSys, List.mem_map] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [List.mem_filter] at hi
    obtain ⟨_, his⟩ := hi
    cases hp : p i with
    | none => rw [hp] at his; exact absurd his (by simp)
    | some b =>
        show linEqHolds (unitVec i, (some b).getD false) x = true
        rw [linEqHolds, dot_unitVec_left]
        exact beq_iff_eq.mpr (h i b hp)

/-- **Prop. 3.1(a)**: todo cubo es un conjunto afín. -/
theorem cube_isAffineSet {n : Nat} (p : Pat n) : IsAffineSet (inCube p) :=
  ⟨cubeSys p, fun x => (cubeSys_linSat p x).symm⟩

/-- **Cubierta afín disjunta (ADSOP)** con las piezas de la lista `U`. -/
def AdsopPieces (n : Nat) (U : List (Assignment n → Bool)) (g : Assignment n → Bool) : Prop :=
  (∀ h ∈ U, IsAffineSet h)
    ∧ (∀ x, g x = true ↔ ∃ h ∈ U, h x = true)
    ∧ (∀ h ∈ U, ∀ h' ∈ U, h ≠ h' → ∀ x, ¬ (h x = true ∧ h' x = true))

/-- **Teo. 3.4 (pieza afín)**: un conjunto afín es una ADSOP de una pieza. -/
theorem adsopPieces_one {n : Nat} {g : Assignment n → Bool} (h : IsAffineSet g) :
    AdsopPieces n [g] g := by
  refine ⟨?_, ?_, ?_⟩
  · intro h' hh
    rw [List.mem_cons] at hh
    rcases hh with rfl | hh
    · exact h
    · cases hh
  · intro x
    constructor
    · intro hx
      exact ⟨g, List.mem_cons_self, hx⟩
    · rintro ⟨h', hh, hx⟩
      rw [List.mem_cons] at hh
      rcases hh with rfl | hh
      · exact hx
      · cases hh
  · intro h' hh h'' hh' hne
    rw [List.mem_cons] at hh hh'
    rcases hh with rfl | hh
    · rcases hh' with rfl | hh'
      · exact absurd rfl hne
      · cases hh'
    · cases hh

/-- **Prop. 3.1(a)**: una DSOP de `K` cubos es una cubierta afín de `K` piezas
(`A(F) ≤ K(F)`). -/
theorem adsopPieces_of_isDsop {n : Nat} {U : List (Pat n)} {g : Assignment n → Bool}
    (h : isDsop n U g) :
    AdsopPieces n (U.map (fun p => inCube p)) g := by
  refine ⟨?_, ?_, ?_⟩
  · intro h' hh
    rw [List.mem_map] at hh
    obtain ⟨p, _, rfl⟩ := hh
    exact cube_isAffineSet p
  · intro x
    rw [h.1 x]
    constructor
    · rintro ⟨p, hp, hpx⟩
      exact ⟨inCube p, List.mem_map.mpr ⟨p, hp, rfl⟩, hpx⟩
    · rintro ⟨h', hh, hhx⟩
      rw [List.mem_map] at hh
      obtain ⟨p, hp, rfl⟩ := hh
      exact ⟨p, hp, hhx⟩
  · intro h' hh h'' hh' hne x hx
    rw [List.mem_map] at hh hh'
    obtain ⟨p, hp, rfl⟩ := hh
    obtain ⟨q, hq, rfl⟩ := hh'
    have hpq : p ≠ q := fun hpq => hne (by rw [hpq])
    exact h.2.2 p hp q hq hpq x hx

/-! ## Ejemplos y comprobaciones -/

/-- La paridad como sistema de un bloque: `⊕ xᵢ = true`. -/
def parityRows (n : Nat) : Fin 1 → Assignment n := fun _ => fun _ => true

theorem parityRows_indep {n : Nat} (hn : 1 ≤ n) : RowsIndep (parityRows n) := by
  intro s t hst
  funext j
  have hj : j = 0 := by
    apply Fin.ext
    have := j.isLt
    omega
  rw [hj]
  have h0 := congrFun hst ⟨0, hn⟩
  have hval : ∀ u : Assignment 1, sumRows (parityRows n) u ⟨0, hn⟩ = u 0 := by
    intro u
    rw [sumRows_step]
    have htail : (fun i : Fin 0 => u i.succ) = zeroA 0 := by
      funext i
      exact i.elim0
    rw [htail, sumRows_zero]
    show (maskV (u 0) (parityRows n 0) ⟨0, hn⟩ ^^ (zeroA n) ⟨0, hn⟩) = u 0
    cases hu : u 0 <;> simp [maskV, zeroA, parityRows, hu]
  have hs : sumRows (parityRows n) s ⟨0, hn⟩ = s 0 := hval s
  have ht : sumRows (parityRows n) t ⟨0, hn⟩ = t 0 := hval t
  rw [← hs, ← ht]
  exact h0

/-- La paridad como forma lineal: `parity x = x · 1`. -/
theorem parity_eq_dot : (n : Nat) → (a : Assignment n) → parity a = dot n a (fun _ => true)
  | 0, a => rfl
  | k + 1, a => by
      show (a 0 ^^ parity (fun i => a i.succ))
          = ((a 0 && true) ^^ dot k (fun i => a i.succ) (fun _ => true))
      rw [parity_eq_dot k (fun i => a i.succ)]
      cases a 0 <;> rfl

theorem parityRows_linSys {n : Nat} (x : Assignment n) :
    linSys (parityRows n) (fun _ : Fin 1 => true) x = parity x := by
  apply bool_eq_of_iff
  rw [linSys_eq_true, parity_eq_dot n x]
  constructor
  · intro h
    have h0 : dot n (fun _ : Fin n => true) x = true := h 0
    rw [dot_comm n (fun _ : Fin n => true) x] at h0
    exact h0
  · intro h j
    have hj : j = (0 : Fin 1) := by
      apply Fin.ext
      have := j.isLt
      omega
    rw [hj]
    have h0 : dot n (fun _ : Fin n => true) x = true := by
      rw [dot_comm n (fun _ : Fin n => true) x]
      exact h
    exact h0

theorem satCount_congr_fn {n : Nat} {g h : Assignment n → Bool} (he : ∀ x, g x = h x) :
    satCount n g = satCount n h := by
  show ((allAssignments n).filter g).length = ((allAssignments n).filter h).length
  rw [List.filter_congr (fun x _ => he x)]

theorem walsh_congr {n : Nat} {f g : Assignment n → Int} (h : ∀ x, f x = g x)
    (α : Assignment n) : walsh n f α = walsh n g α := by
  rw [walsh, walsh]
  apply sumAll_congr
  intro x
  rw [h x]

theorem fourierSparsity_congr {n : Nat} {f g : Assignment n → Int} (h : ∀ x, f x = g x) :
    fourierSparsity n f = fourierSparsity n g := by
  show ((allAssignments n).filter (fun α => decide (walsh n f α ≠ 0))).length
      = ((allAssignments n).filter (fun α => decide (walsh n g α ≠ 0))).length
  rw [List.filter_congr (fun α _ => by rw [walsh_congr h α])]

/-- **Teo. 3.4 en la paridad** (`k = 1`, `d = n − 1`): `|O_n| = 2^{n−1}` y la función de
paridad tiene exactamente `2 = 2^{n−(n−1)}` coeficientes de Fourier no nulos. -/
theorem parity_teo34 {n : Nat} (hn : 1 ≤ n) :
    satCount n parity = 2 ^ (n - 1)
      ∧ fourierSparsity n (fun x => if parity x then (1 : Int) else 0) = 2 := by
  have hind : RowsIndep (parityRows n) := parityRows_indep hn
  have hsat : satCount n (linSys (parityRows n) (fun _ => true)) = 2 ^ (n - 1) :=
    linSys_satCount (parityRows n) (fun _ => true) hind
  have hsp : fourierSparsity n
      (fun x => if linSys (parityRows n) (fun _ => true) x then (1 : Int) else 0) = 2 := by
    have h2 := fourierSparsity_linSys (parityRows n) (fun _ => true) hind
    simpa using h2
  refine ⟨?_, ?_⟩
  · rw [← hsat]
    exact satCount_congr_fn (fun x => (parityRows_linSys x).symm)
  · rw [← hsp]
    exact fourierSparsity_congr (fun x => by rw [parityRows_linSys x])

/-- Paridad, `n = 3`: `|O_3| = 4` y dos coeficientes de Fourier no nulos. -/
example : satCount 3 (linSys (parityRows 3) (fun _ => true)) = 4 := by decide

example : fourierSparsity 3 (fun x =>
    if linSys (parityRows 3) (fun _ => true) x then (1 : Int) else 0) = 2 := by decide

/-- Un sistema de dos bloques (`x₀ = 1`, `x₁ ⊕ x₂ = 0`, `n = 3`): `|H| = 2`, `s = 4`. -/
def twoRows : Fin 2 → Assignment 3 := fun j =>
  if j = 0 then fun i => decide (i = 0) else fun i => decide (i = 1 ∨ i = 2)
def twoRhs : Fin 2 → Bool := fun j => decide (j = 0)

example : satCount 3 (linSys twoRows twoRhs) = 2 := by decide

example : fourierSparsity 3 (fun x =>
    if linSys twoRows twoRhs x then (1 : Int) else 0) = 4 := by decide

end Riveros.SAT
