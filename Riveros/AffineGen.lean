import Riveros.Affine

/-!
# P4.3 (cierre) — Teo. 3.4 para **sistemas lineales arbitrarios**

`Riveros/Affine.lean` demostró el Teo. 3.4 (subespacio afín y Fourier) para sistemas de
filas **linealmente independientes**. Aquí se cierra el caso general: cualquier lista de
ecuaciones lineales sobre `𝔽₂ⁿ` es, o bien **insatisfacible**, o bien equivalente a un
sistema de filas linealmente independientes.

Resultado central:

- **`linSys_reduce`**: para toda familia `R : Fin k → Assignment n` y `b : Fin k → Bool`,
  o bien `linSys R b` es idénticamente `false`, o bien existen `k'`, `R'`, `b'` con
  `RowsIndep R'` y `∀ x, linSys R b x = linSys R' b' x`.
- **`linSat_reduce`**: lo mismo para listas de ecuaciones `List (LinEq n)`.

Consecuencias (todas [DEMOSTRADO]):

- **`affine_teo34_general`** (Teo. 3.4 completo): para todo sistema `L` sobre `n`
  variables, o bien `|H| = 0` y `s(1_H) = 0`, o bien existe `d ≤ n` con `|H| = 2^d` y
  exactamente `2^{n−d}` coeficientes de Fourier no nulos.
- **`linSys_indep_consistent`**: un sistema con filas independientes siempre es
  consistente (`∃ x, linSys r b x = true`), y tiene `2^{n−k}` soluciones.
- **`linSys_dim_unique`**: la dimensión no depende del sistema de filas elegido: dos
  sistemas independientes que definen el mismo conjunto tienen el mismo `k`.
- **`linSys_mem_iff_zero`**: si `x₀` es solución, `H = x₀ ⊕ H₀` donde
  `H₀ = {z : ∀ j, r j · z = false}` es el subespacio (traslación por un vector).
- **`linSat_satCount_dichotomy`**, **`linSat_fourierSparsity_dichotomy`**: formas separadas.

Estrategia de la prueba de `linSys_reduce` (inducción sobre `k`):

- Se elimina una fila `v` contra un sistema independiente `R'` ya reducido:
  - si `v` **está** en el espacio de filas (`inRows k' R' v = true`), se extrae un
    testigo `s₀` con `sumRows R' s₀ = v` y se evalúa el valor constante de `v·x` sobre
    la solución (`xorFold (s₀ ∧ b')`): o la ecuación es redundante (mismo sistema) o es
    contradictoria (sistema insatisfacible);
  - si `v` **no** está en el espacio de filas, `(v, R')` sigue siendo independiente
    (`rowsIndep_cons`).
- El paso usa la aditividad de `sumRows` (`sumRows_vxor`) y la linealidad del producto
  escalar (`dot_sumRows`).

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Álgebra de `vxor` y aditividad de `sumRows` -/

theorem vxor_comm {n : Nat} (a b : Assignment n) : vxor a b = vxor b a := by
  funext i
  simp only [vxor]
  exact Bool.xor_comm (a i) (b i)

theorem vxor_assoc {n : Nat} (a b c : Assignment n) :
    vxor (vxor a b) c = vxor a (vxor b c) := by
  funext i
  simp only [vxor]
  exact Bool.xor_assoc (a i) (b i) (c i)

/-- La máscara reparte la suma: `maskV (a ⊕ b) v = maskV a v ⊕ maskV b v`. -/
theorem maskV_vxor {n : Nat} (a b : Bool) (v : Assignment n) :
    maskV (a ^^ b) v = vxor (maskV a v) (maskV b v) := by
  funext i
  simp only [maskV, vxor]
  cases a <;> cases b <;> cases v i <;> decide

/-- Reordenamiento de cuatro bits: `(a⊕b)⊕(c⊕d) = (a⊕c)⊕(b⊕d)`. -/
theorem xor4 (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Aditividad de `sumRows`**: `sumRows r (s ⊕ t) = sumRows r s ⊕ sumRows r t`. -/
theorem sumRows_vxor {n : Nat} : (k : Nat) → (r : Fin k → Assignment n) →
    (s t : Assignment k) → sumRows r (vxor s t) = vxor (sumRows r s) (sumRows r t)
  | 0, r, s, t => (vxor_self (zeroA n)).symm
  | k + 1, r, s, t => by
      rw [sumRows_step r (vxor s t), sumRows_step r s, sumRows_step r t]
      have htail : (fun i : Fin k => (vxor s t) i.succ)
          = vxor (fun i : Fin k => s i.succ) (fun i : Fin k => t i.succ) := rfl
      rw [htail]
      rw [sumRows_vxor k (fun i => r i.succ) (fun i => s i.succ) (fun i => t i.succ)]
      have h0 : (vxor s t) 0 = (s 0 ^^ t 0) := rfl
      rw [h0, maskV_vxor]
      funext i
      exact xor4 _ _ _ _

/-! ## El producto escalar de una suma de filas -/

/-- **Linealidad**: `(Σ_j s_j r_j)·x = ⊕_j (s_j ∧ r_j·x)`. -/
theorem dot_sumRows {n : Nat} : (k : Nat) → (r : Fin k → Assignment n) →
    (s : Assignment k) → (x : Assignment n) →
    dot n (sumRows r s) x = xorFold k (fun j => s j && dot n (r j) x)
  | 0, r, s, x => dot_zero_left n x
  | k + 1, r, s, x => by
      rw [sumRows_step]
      have hx : dot n (vxor (maskV (s 0) (r 0))
            (sumRows (fun i => r i.succ) (fun i => s i.succ))) x
          = (dot n (maskV (s 0) (r 0)) x
              ^^ dot n (sumRows (fun i => r i.succ) (fun i => s i.succ)) x) :=
        dot_xor_left n (maskV (s 0) (r 0))
          (sumRows (fun i => r i.succ) (fun i => s i.succ)) x
      rw [hx, dot_maskV n (s 0) (r 0) x]
      rw [dot_sumRows k (fun i => r i.succ) (fun i => s i.succ) x]
      rfl

/-- **Valor constante sobre las soluciones**: si `x` satisface `linSys r b` entonces
`(Σ_j s_j r_j)·x = ⊕_j (s_j ∧ b_j)`. -/
theorem dot_sumRows_of_linSys {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    {x : Assignment n} (hx : linSys r b x = true) (s : Assignment k) :
    dot n (sumRows r s) x = xorFold k (fun j => s j && b j) := by
  rw [dot_sumRows]
  congr 1
  funext j
  rw [linSys_eq_true] at hx
  rw [hx j]

/-! ## Extensión de una familia independiente -/

/-- `sumRows` de la familia `Fin.cases v R` es `maskV (s 0) v ⊕ sumRows R (tail s)`. -/
theorem sumRows_cases {n k : Nat} (R : Fin k → Assignment n) (v : Assignment n)
    (u : Assignment (k + 1)) :
    sumRows (fun j : Fin (k + 1) => Fin.cases v R j) u
      = vxor (maskV (u 0) v) (sumRows R (fun i => u i.succ)) := rfl

theorem xor_solve_left (a b c : Bool) (h : a = (b ^^ c)) : b = (a ^^ c) := by
  cases b <;> cases c <;> simp_all

theorem xor_solve_right (a b c : Bool) (h : (a ^^ b) = c) : a = (c ^^ b) := by
  cases a <;> cases b <;> simp_all

/-- **Extensión**: si `R` es independiente y `v` no está en su espacio de filas, entonces
`(v, R)` es independiente. -/
theorem rowsIndep_cons {n k : Nat} (R : Fin k → Assignment n) (v : Assignment n)
    (hind : RowsIndep R) (hnot : ∀ s : Assignment k, sumRows R s ≠ v) :
    RowsIndep (fun j : Fin (k + 1) => Fin.cases v R j) := by
  intro s t hst
  rw [sumRows_cases R v s, sumRows_cases R v t] at hst
  cases hs : s 0 <;> cases ht : t 0
  · -- `false, false`
    simp only [hs, ht, maskV_false, vxor_zero_left] at hst
    have hte : (fun i : Fin k => s i.succ) = (fun i : Fin k => t i.succ) := hind _ _ hst
    calc s = consAssign (s 0) (fun i => s i.succ) := (consAssign_eta s).symm
      _ = consAssign (t 0) (fun i => t i.succ) := by rw [hs, ht, hte]
      _ = t := consAssign_eta t
  · -- `false, true`: `sumRows R s' = v ⊕ sumRows R t'`
    simp only [hs, ht, maskV_false, maskV_true, vxor_zero_left] at hst
    have hv : v = vxor (sumRows R (fun i : Fin k => s i.succ))
        (sumRows R (fun i : Fin k => t i.succ)) := by
      funext i
      have hi : (sumRows R (fun i : Fin k => s i.succ)) i
          = (v i ^^ (sumRows R (fun i : Fin k => t i.succ)) i) := congrFun hst i
      show v i = ((sumRows R (fun i : Fin k => s i.succ)) i
          ^^ (sumRows R (fun i : Fin k => t i.succ)) i)
      cases h1 : v i <;> cases h2 : (sumRows R (fun i : Fin k => t i.succ)) i <;>
        simp_all
    rw [← sumRows_vxor] at hv
    exact absurd hv.symm (hnot _)
  · -- `true, false`
    simp only [hs, ht, maskV_false, maskV_true, vxor_zero_left] at hst
    have hv : v = vxor (sumRows R (fun i : Fin k => t i.succ))
        (sumRows R (fun i : Fin k => s i.succ)) := by
      funext i
      have hi : ((v i) ^^ (sumRows R (fun i : Fin k => s i.succ)) i)
          = (sumRows R (fun i : Fin k => t i.succ)) i := congrFun hst i
      show v i = ((sumRows R (fun i : Fin k => t i.succ)) i
          ^^ (sumRows R (fun i : Fin k => s i.succ)) i)
      cases h1 : v i <;> cases h2 : (sumRows R (fun i : Fin k => s i.succ)) i <;>
        simp_all
    rw [← sumRows_vxor] at hv
    exact absurd hv.symm (hnot _)
  · -- `true, true`: se cancela `v`
    simp only [hs, ht, maskV_true] at hst
    have h1 : sumRows R (fun i : Fin k => s i.succ) = sumRows R (fun i : Fin k => t i.succ) :=
      vxor_cancel_left v _ _ hst
    have hte : (fun i : Fin k => s i.succ) = (fun i : Fin k => t i.succ) := hind _ _ h1
    calc s = consAssign (s 0) (fun i => s i.succ) := (consAssign_eta s).symm
      _ = consAssign (t 0) (fun i => t i.succ) := by rw [hs, ht, hte]
      _ = t := consAssign_eta t

/-! ## Descomposición de `linSys` por la primera fila -/

theorem linSys_cons_eq {n k : Nat} (R : Fin (k + 1) → Assignment n)
    (b : Fin (k + 1) → Bool) (x : Assignment n) :
    linSys R b x
      = ((dot n (R 0) x == b 0)
          && linSys (fun i => R i.succ) (fun i => b i.succ) x) := rfl

/-! ## Reducción de un sistema arbitrario a uno independiente (o insatisfacible) -/

/-- **Reducción**: toda familia de `k` ecuaciones lineales (posiblemente dependientes) es
o bien insatisfacible, o bien equivalente a una familia linealmente independiente. -/
theorem linSys_reduce {n : Nat} :
    (k : Nat) → (R : Fin k → Assignment n) → (b : Fin k → Bool) →
      (∃ (k' : Nat) (R' : Fin k' → Assignment n) (b' : Fin k' → Bool),
          RowsIndep R' ∧ ∀ x, linSys R b x = linSys R' b' x)
      ∨ (∀ x, linSys R b x = false)
  | 0, R, b => Or.inl ⟨0, R, b, (fun s t _ => by funext i; exact i.elim0), fun _ => rfl⟩
  | k + 1, R, b => by
      rcases linSys_reduce k (fun i => R i.succ) (fun i => b i.succ) with
        ⟨k', R', b', hind, heq⟩ | hunsat
      · have hcons : ∀ x, linSys R b x
            = ((dot n (R 0) x == b 0) && linSys R' b' x) := fun x => by
          rw [linSys_cons_eq R b x, heq x]
        cases hin : inRows k' R' (R 0)
        · -- `R 0` no está en el espacio de filas: se añade como fila independiente
          have hnot : ∀ s : Assignment k', sumRows R' s ≠ R 0 := by
            intro s hs
            have h1 : inRows k' R' (R 0) = true := (inRows_eq_true k' R' (R 0)).mpr ⟨s, hs⟩
            rw [hin] at h1
            exact Bool.noConfusion h1
          refine Or.inl ⟨k' + 1, fun j => Fin.cases (R 0) R' j,
            fun j => Fin.cases (b 0) b' j, rowsIndep_cons R' (R 0) hind hnot, fun x => ?_⟩
          rw [hcons x, linSys_cons_eq (fun j => Fin.cases (R 0) R' j)
            (fun j => Fin.cases (b 0) b' j) x]
          rfl
        · -- `R 0` está en el espacio de filas
          obtain ⟨s0, hs0⟩ := (inRows_eq_true k' R' (R 0)).mp hin
          have hdotv : ∀ x, linSys R' b' x = true →
              dot n (R 0) x = xorFold k' (fun j => s0 j && b' j) := by
            intro x hx
            rw [← hs0]
            exact dot_sumRows_of_linSys R' b' hx s0
          by_cases hbc : xorFold k' (fun j => s0 j && b' j) = b 0
          · -- la ecuación es redundante
            refine Or.inl ⟨k', R', b', hind, fun x => ?_⟩
            rw [hcons x]
            by_cases hx : linSys R' b' x = true
            · rw [hx, hdotv x hx, hbc]
              simp
            · have hx' : linSys R' b' x = false := by
                cases h : linSys R' b' x <;> simp_all
              rw [hx', Bool.and_false]
          · -- la ecuación contradice al sistema
            refine Or.inr (fun x => ?_)
            rw [hcons x]
            by_cases hx : linSys R' b' x = true
            · have h1 : dot n (R 0) x = xorFold k' (fun j => s0 j && b' j) := hdotv x hx
              have hne : (dot n (R 0) x == b 0) = false := by
                cases h : (dot n (R 0) x == b 0) with
                | false => rfl
                | true => exact absurd (beq_iff_eq.mp h) (by rw [h1]; exact hbc)
              rw [hne]
              simp
            · have hx' : linSys R' b' x = false := by
                cases h : linSys R' b' x <;> simp_all
              rw [hx', Bool.and_false]
      · -- la cola ya era insatisfacible
        exact Or.inr (fun x => by
          rw [linSys_cons_eq R b x, hunsat x]
          simp)

/-! ## Puente lista ↔ familia -/

/-- `allFin` sobre `l.length` es `List.all` a lo largo de `l.get`. -/
theorem allFin_get {α : Type} : (l : List α) → (f : α → Bool) →
    allFin l.length (fun j => f (l.get j)) = l.all f
  | [], f => rfl
  | a :: t, f => by
      have h0 : (a :: t).get (0 : Fin (t.length + 1)) = a := List.get_cons_zero
      have htail : (fun i : Fin t.length => f ((a :: t).get i.succ)) = fun i => f (t.get i) := by
        funext i
        rfl
      have hgoal : allFin (a :: t).length (fun j => f ((a :: t).get j))
          = (f ((a :: t).get (0 : Fin (t.length + 1)))
              && allFin t.length (fun i => f ((a :: t).get i.succ))) := rfl
      rw [hgoal, h0, htail, allFin_get t f, List.all_cons]

/-- Filas de una lista de ecuaciones, como familia indexada por `Fin L.length`. -/
def rowsOf {n : Nat} (L : List (LinEq n)) : Fin L.length → Assignment n :=
  fun j => (L.get j).1

/-- Términos independientes de una lista de ecuaciones. -/
def rhsOf {n : Nat} (L : List (LinEq n)) : Fin L.length → Bool :=
  fun j => (L.get j).2

/-- **`linSat` es un `linSys`**: la lista de ecuaciones y su familia de filas coinciden. -/
theorem linSat_eq_linSys {n : Nat} (L : List (LinEq n)) (x : Assignment n) :
    linSat L x = linSys (rowsOf L) (rhsOf L) x := by
  have h : linSat L x = L.all (fun e : LinEq n => (dot n e.1 x == e.2)) := rfl
  rw [h, linSys, ← allFin_get L (fun e : LinEq n => (dot n e.1 x == e.2))]
  rfl

/-- **Reducción para listas**: toda lista de ecuaciones es insatisfacible o equivalente a
un sistema de filas linealmente independientes. -/
theorem linSat_reduce {n : Nat} (L : List (LinEq n)) :
    (∃ (k : Nat) (R : Fin k → Assignment n) (b : Fin k → Bool),
        RowsIndep R ∧ ∀ x, linSat L x = linSys R b x)
      ∨ (∀ x, linSat L x = false) := by
  rcases linSys_reduce L.length (rowsOf L) (rhsOf L) with ⟨k, R, b, hind, heq⟩ | hunsat
  · exact Or.inl ⟨k, R, b, hind, fun x => by rw [linSat_eq_linSys, heq x]⟩
  · exact Or.inr (fun x => by rw [linSat_eq_linSys, hunsat x])

/-- Un sistema con filas independientes **siempre** es consistente. -/
theorem linSys_indep_consistent {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    (hind : RowsIndep r) : ∃ x : Assignment n, linSys r b x = true := by
  have hpos : 0 < satCount n (linSys r b) := by
    rw [linSys_satCount r b hind]
    exact Nat.pow_pos (by decide : 0 < 2)
  have hne : ((allAssignments n).filter (linSys r b)) ≠ [] := by
    intro hnil
    have hsc0 : satCount n (linSys r b) = 0 := by
      show ((allAssignments n).filter (linSys r b)).length = 0
      rw [hnil]
      rfl
    rw [hsc0] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter] at hx
  exact ⟨x, hx.2⟩

/-- El predicado vacío no tiene modelos. -/
theorem satCount_false (n : Nat) : satCount n (fun _ : Assignment n => false) = 0 := by
  show ((allAssignments n).filter (fun _ : Assignment n => false)).length = 0
  have hnil : ((allAssignments n).filter (fun _ : Assignment n => false)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a _ h
    exact absurd h (by simp)
  rw [hnil]
  rfl

/-- **Recuento (dicotomía)**: `|H| = 0` o `|H| = 2^d` con `d ≤ n`. -/
theorem linSat_satCount_dichotomy {n : Nat} (L : List (LinEq n)) :
    satCount n (linSat L) = 0
      ∨ ∃ d : Nat, d ≤ n ∧ satCount n (linSat L) = 2 ^ d := by
  rcases linSat_reduce L with ⟨k, R, b, hind, heq⟩ | hunsat
  · refine Or.inr ⟨n - k, Nat.sub_le n k, ?_⟩
    have h1 : satCount n (linSat L) = satCount n (linSys R b) := satCount_congr_fn heq
    rw [h1, linSys_satCount R b hind]
  · refine Or.inl ?_
    have h1 : satCount n (linSat L) = satCount n (fun _ => false) :=
      satCount_congr_fn hunsat
    rw [h1]
    exact satCount_false n

/-- La función nula tiene espectro nulo: `s(0) = 0`. -/
theorem fourierSparsity_zero_fn (n : Nat) :
    fourierSparsity n (fun _ : Assignment n => (0 : Int)) = 0 := by
  show ((allAssignments n).filter (fun α => decide (walsh n (fun _ => (0 : Int)) α ≠ 0))).length
    = 0
  have hz : ∀ α : Assignment n, walsh n (fun _ => (0 : Int)) α = 0 := by
    intro α
    rw [walsh]
    have hfun : (fun x : Assignment n => sign α x * (0 : Int)) = fun _ => 0 := by
      funext x; exact Int.mul_zero _
    rw [hfun]
    exact sumAll_zero n
  have hnil : ((allAssignments n).filter
      (fun α => decide (walsh n (fun _ => (0 : Int)) α ≠ 0))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro α _ hdec
    exact (of_decide_eq_true hdec) (hz α)
  rw [hnil]
  rfl

/-- **Dispersión de Fourier (dicotomía)**: `s(1_H) = 0` o `s(1_H) = 2^k` con `k ≤ n`. -/
theorem linSat_fourierSparsity_dichotomy {n : Nat} (L : List (LinEq n)) :
    fourierSparsity n (fun x => if linSat L x then (1 : Int) else 0) = 0
      ∨ ∃ k : Nat, k ≤ n
          ∧ fourierSparsity n (fun x => if linSat L x then (1 : Int) else 0) = 2 ^ k := by
  rcases linSat_reduce L with ⟨k, R, b, hind, heq⟩ | hunsat
  · refine Or.inr ⟨k, rowsIndep_k_le_n hind, ?_⟩
    rw [fourierSparsity_congr (fun x => by rw [heq x])]
    exact fourierSparsity_linSys R b hind
  · refine Or.inl ?_
    have h1 : fourierSparsity n (fun x => if linSat L x then (1 : Int) else 0)
        = fourierSparsity n (fun _ => (0 : Int)) :=
      fourierSparsity_congr (fun x => by rw [hunsat x]; rfl)
    rw [h1]
    exact fourierSparsity_zero_fn n

/-- **Teo. 3.4 (subespacio afín y Fourier), forma general**: para cualquier sistema de
ecuaciones lineales `L` sobre `n` variables, o bien el conjunto de soluciones es vacío
(`|H| = 0`, espectro nulo), o bien tiene dimensión `d ≤ n`: `|H| = 2^d` y exactamente
`2^{n−d}` coeficientes de Fourier no nulos. -/
theorem affine_teo34_general {n : Nat} (L : List (LinEq n)) :
    (satCount n (linSat L) = 0
      ∧ fourierSparsity n (fun x => if linSat L x then (1 : Int) else 0) = 0)
    ∨ ∃ d : Nat, d ≤ n
        ∧ satCount n (linSat L) = 2 ^ d
        ∧ fourierSparsity n (fun x => if linSat L x then (1 : Int) else 0) = 2 ^ (n - d) := by
  rcases linSat_reduce L with ⟨k, R, b, hind, heq⟩ | hunsat
  · have hk := rowsIndep_k_le_n hind
    refine Or.inr ⟨n - k, Nat.sub_le n k, ?_, ?_⟩
    · have h1 : satCount n (linSat L) = satCount n (linSys R b) := satCount_congr_fn heq
      rw [h1, linSys_satCount R b hind]
    · have h1 : fourierSparsity n (fun x => if linSat L x then (1 : Int) else 0)
          = fourierSparsity n (fun x => if linSys R b x then (1 : Int) else 0) :=
        fourierSparsity_congr (fun x => by rw [heq x])
      rw [h1, fourierSparsity_linSys R b hind]
      congr 1
      omega
  · refine Or.inl ⟨?_, ?_⟩
    · have h1 : satCount n (linSat L) = satCount n (fun _ => false) := satCount_congr_fn hunsat
      rw [h1]
      exact satCount_false n
    · have h1 : fourierSparsity n (fun x => if linSat L x then (1 : Int) else 0)
          = fourierSparsity n (fun _ => (0 : Int)) :=
        fourierSparsity_congr (fun x => by rw [hunsat x]; rfl)
      rw [h1]
      exact fourierSparsity_zero_fn n

/-- **Teo. 3.4 (pieza única)**: todo conjunto afín es una ADSOP de una pieza. -/
theorem isolated_adsop {n : Nat} (L : List (LinEq n)) :
    AdsopPieces n [linSat L] (linSat L) :=
  adsopPieces_one ⟨L, fun _ => rfl⟩

/-- **Unicidad de la dimensión**: dos sistemas independientes que definen el mismo
conjunto tienen el mismo número de filas. -/
theorem linSys_dim_unique {n k k' : Nat}
    (R : Fin k → Assignment n) (b : Fin k → Bool) (R' : Fin k' → Assignment n)
    (b' : Fin k' → Bool) (h : RowsIndep R) (h' : RowsIndep R')
    (heq : ∀ x, linSys R b x = linSys R' b' x) : k = k' := by
  have e1 : satCount n (linSys R b) = satCount n (linSys R' b') := satCount_congr_fn heq
  rw [linSys_satCount R b h, linSys_satCount R' b' h'] at e1
  have hle := rowsIndep_k_le_n h
  have hle' := rowsIndep_k_le_n h'
  have h1 : n - k ≤ n - k' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq e1)
  have h2 : n - k' ≤ n - k :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq e1.symm)
  omega

/-- **Traslación**: si `x₀` es solución, `x` es solución sii `x₀ ⊕ x` satisface el sistema
homogéneo `{z : ∀ j, r j · z = false}`. -/
theorem linSys_mem_iff_zero {n k : Nat} (r : Fin k → Assignment n) (b : Fin k → Bool)
    {x0 : Assignment n} (hx0 : linSys r b x0 = true) (x : Assignment n) :
    linSys r b x = true ↔ linSys r (fun _ => false) (vxor x0 x) = true := by
  rw [linSys_eq_true, linSys_eq_true]
  have hx0' := (linSys_eq_true r b x0).mp hx0
  constructor
  · intro h j
    have h1 : dot n (r j) x = b j := h j
    have h0 : dot n (r j) x0 = b j := hx0' j
    have hdx : dot n (r j) (vxor x0 x) = (dot n (r j) x0 ^^ dot n (r j) x) :=
      dot_xor_right n (r j) x0 x
    rw [hdx, h0, h1]
    cases b j <;> rfl
  · intro h j
    have h0 : dot n (r j) x0 = b j := hx0' j
    have hdx : dot n (r j) (vxor x0 x) = (dot n (r j) x0 ^^ dot n (r j) x) :=
      dot_xor_right n (r j) x0 x
    have hj := h j
    rw [hdx, h0] at hj
    cases hb : b j with
    | false => rw [hb] at hj; simpa using hj
    | true => rw [hb] at hj; simpa using hj

/-- Un conjunto afín es, por definición, el conjunto de soluciones de un sistema. -/
theorem linSat_isAffineSet {n : Nat} (L : List (LinEq n)) : IsAffineSet (linSat L) :=
  ⟨L, fun _ => rfl⟩

/-! ## Ejemplos y comprobaciones -/

/-- Sistema dependiente: `x₀ = 1` repetida dos veces (filas iguales) sigue teniendo `|H| = 4`
en `n = 3` y `s = 2`; el sistema con dos filas iguales es reducible a una. -/
def dupRows : Fin 2 → Assignment 3 := fun _ i => decide (i = 0)
def dupRhs : Fin 2 → Bool := fun _ => true

example : satCount 3 (linSys dupRows dupRhs) = 4 := by decide

example : fourierSparsity 3 (fun x =>
    if linSys dupRows dupRhs x then (1 : Int) else 0) = 2 := by decide

/-- Sistema contradictorio: `x₀ = 1` y `x₀ = 0`. -/
def contraRows : Fin 2 → Assignment 3 := fun _ i => decide (i = 0)
def contraRhs : Fin 2 → Bool := fun j => decide (j = 0)

example : satCount 3 (linSys contraRows contraRhs) = 0 := by decide

example : fourierSparsity 3 (fun x =>
    if linSys contraRows contraRhs x then (1 : Int) else 0) = 0 := by decide

/-- Fila nula con término `true`: `0·x = 1` no tiene solución. -/
def zeroRow : Fin 1 → Assignment 3 := fun _ _ => false
def zeroRhsTrue : Fin 1 → Bool := fun _ => true
def zeroRhsFalse : Fin 1 → Bool := fun _ => false

example : satCount 3 (linSys zeroRow zeroRhsTrue) = 0 := by decide

example : satCount 3 (linSys zeroRow zeroRhsFalse) = 8 := by decide

example : fourierSparsity 3 (fun x =>
    if linSys zeroRow zeroRhsFalse x then (1 : Int) else 0) = 1 := by decide

end Riveros.SAT
