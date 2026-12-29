import Riveros.CubeInter
import Riveros.MaskAlgebra

/-!
# P4.6 — Consultas puntuales sobre la representación comprimida (Prop. 3.1, Prop. 3.3)

Fuente: O. Riveros, *Consultas comprimidas sobre la Ecuación SAT*, §3
(Prop. 3.1: el bit es evaluación directa; Prop. 3.3: consulta de bloque).

Contenido:

- `assignOf n k`: la asignación de posición `k` (los bits de `k`, bit más significativo
  primero); es la inversa de `pos` en `[0, 2^n)`.
- **`pos_assignOf`**: `k < 2^n → pos (assignOf n k) = k`.
- **`bit_query`** (Prop. 3.1): `(mask n (falsifies F)).testBit k = falsifies F (assignOf n k)`:
  el bit `k` de la Ecuación SAT es la evaluación de `F` en `assignOf n k` (una evaluación
  de `m` cláusulas, `falsifies` es un `List.any` sobre `F`).
- **`bit_query_cov`**: variante por DSOP: el mismo bit es `cov n (trace n F) (assignOf n k)`,
  i.e. `|U|` tests de pertenencia a cubo (cada uno, `n` comparaciones de coordenada).
- **`assignOf_block`** (Prop. 3.3, alineación): si `k` es múltiplo de `2^r` y `j < 2^r`,
  entonces `assignOf n (k + j)` y `assignOf n k` coinciden en las primeras `n − r`
  coordenadas; los `2^r` bits del bloque `[k, k+2^r)` son la tabla de verdad de la función
  residual sobre ese subcubo.
- **`assignOf_block_ne`**: si el bloque cabe en `[0, 2^n)`, esas `2^r` asignaciones son dos
  a dos distintas.
- **`bit_block`**: reúne las dos anteriores: el bit `k + j` es la evaluación de `F` en
  `assignOf n (k + j)` y esa asignación coincide en sus `n − r` primeras coordenadas con
  `assignOf n k`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## La asignación de posición `k` -/

/-- Asignación de posición `k`: la coordenada `i` es el bit `n−1−i` de `k`. -/
def assignOf (n : Nat) (k : Nat) : Assignment n :=
  fun i => k.testBit (n - (i.val + 1))

/-- Los exponentes a 1 de `assignOf n k` son los de `k`, cuando `k < 2^n`. -/
theorem mem_ones_assignOf {n k e : Nat} (hk : k < 2 ^ n) :
    e ∈ ones n (assignOf n k) ↔ e ∈ exps k := by
  rw [mem_ones_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hlt : n - (i.val + 1) < n := by have := i.isLt; omega
    exact mem_exps.mpr ⟨lt_succ_of_testBit k _ hi, hi⟩
  · intro h
    obtain ⟨_, hbit⟩ := mem_exps.mp h
    -- cota: `2^e ≤ k`
    have hle : 2 ^ e ≤ k := by
      have h1 := pow_le_powSum (exps k) e h
      rwa [← exps_powSum k] at h1
    have hlt : e < n := by
      apply Classical.byContradiction
      intro hge
      have h2 : 2 ^ n ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    refine ⟨⟨n - (e + 1), by omega⟩, ?_, ?_⟩
    · show k.testBit (n - ((n - (e + 1)) + 1)) = true
      have hex : n - ((n - (e + 1)) + 1) = e := by omega
      rw [hex]
      exact hbit
    · show e = n - ((n - (e + 1)) + 1)
      omega

/-- **`assignOf` invierte a `pos`**: `pos (assignOf n k) = k` para `k < 2^n`. -/
theorem pos_assignOf {n k : Nat} (hk : k < 2 ^ n) : pos (assignOf n k) = k := by
  rw [pos_eq_powSum_ones]
  have hset : powSum (ones n (assignOf n k)) = powSum (exps k) :=
    powSum_congr_set _ _ (ones_nodup n (assignOf n k)) (exps_nodup k)
      (fun e => mem_ones_assignOf (n := n) (k := k) (e := e) hk)
  rw [hset]
  exact (exps_powSum k).symm

/-- `assignOf` es inyectiva en `[0, 2^n)`. -/
theorem assignOf_inj {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : assignOf n a = assignOf n b) : a = b := by
  rw [← pos_assignOf ha, ← pos_assignOf hb, h]

/-! ## Prop. 3.1: el bit es evaluación directa -/

/-- **Prop. 3.1**: el bit `k` de la Ecuación SAT de `F` es la evaluación de `F` en la
asignación de posición `k`. -/
theorem bit_query (n : Nat) (F : CNF n) {k : Nat} (hk : k < 2 ^ n) :
    (mask n (falsifies F)).testBit k = falsifies F (assignOf n k) := by
  have h := satEquation_bit F (assignOf n k)
  rw [pos_assignOf hk] at h
  exact h

/-- Prop. 3.1, forma «evaluación de `m` cláusulas»: `falsifies` es un `any` sobre las
cláusulas de `F`. -/
theorem falsifies_any_clause (n : Nat) (F : CNF n) (a : Assignment n) :
    falsifies F a = F.any (fun C => clauseFalse C a) := rfl

/-- **Prop. 3.1 vía DSOP**: el mismo bit se decide con `|U|` tests de pertenencia a cubo,
sin evaluar `F`. -/
theorem bit_query_cov (n : Nat) (F : CNF n) {k : Nat} (hk : k < 2 ^ n) :
    (mask n (falsifies F)).testBit k = cov n (trace n F) (assignOf n k) := by
  rw [bit_query n F hk, ← cov_trace n F (assignOf n k)]

/-- La pertenencia a un cubo son `n` comparaciones de coordenada (`inCube` es un `allFin`
sobre las `n` coordenadas). -/
theorem inCube_allFin {n : Nat} (p : Pat n) (a : Assignment n) :
    inCube p a = allFin n (fun i => match p i with
      | none => true
      | some b => a i == b) := rfl

/-! ## Prop. 3.3: consulta de bloque -/

/-- Bajar el bit `t` (con `r ≤ t`) es mirar el bit `t − r` del cociente por `2^r`. -/
theorem testBit_div_two_pow' (k r t : Nat) (ht : r ≤ t) :
    k.testBit t = (k / 2 ^ r).testBit (t - r) := by
  have h := Nat.testBit_div_two_pow (n := r) k (t - r)
  rw [Nat.sub_add_cancel ht] at h
  exact h.symm

/-- **Prop. 3.3 (alineación)**: si `k` es múltiplo de `2^r` y `j < 2^r`, las asignaciones
`assignOf n (k + j)` y `assignOf n k` coinciden en las `n − r` primeras coordenadas. -/
theorem assignOf_block {n r k j : Nat} (hk : k % 2 ^ r = 0) (hj : j < 2 ^ r) :
    ∀ i : Fin n, i.val < n - r → assignOf n (k + j) i = assignOf n k i := by
  intro i hi
  have ht : r ≤ n - (i.val + 1) := by omega
  show (k + j).testBit (n - (i.val + 1)) = k.testBit (n - (i.val + 1))
  have hsum : k + j = 2 ^ r * (k / 2 ^ r) + j := by
    have := Nat.div_add_mod k (2 ^ r)
    omega
  rw [hsum, Nat.testBit_two_pow_mul_add (k / 2 ^ r) hj, if_neg (by omega)]
  exact (testBit_div_two_pow' k r _ ht).symm

/-- **Prop. 3.3 (distinción)**: si el bloque `[k, k+2^r)` cabe en `[0, 2^n)`, las `2^r`
asignaciones `assignOf n (k + j)` (`j < 2^r`) son dos a dos distintas. -/
theorem assignOf_block_ne {n r k : Nat} (hkn : k + 2 ^ r ≤ 2 ^ n)
    {j₁ j₂ : Nat} (hj₁ : j₁ < 2 ^ r) (hj₂ : j₂ < 2 ^ r)
    (h : assignOf n (k + j₁) = assignOf n (k + j₂)) : j₁ = j₂ := by
  have h1 := pos_assignOf (n := n) (k := k + j₁) (by omega)
  have h2 := pos_assignOf (n := n) (k := k + j₂) (by omega)
  rw [h] at h1
  omega

/-- **Prop. 3.3 (bloque = tabla de verdad residual)**: en un bloque alineado `[k, k+2^r)`
(`k` múltiplo de `2^r`, `j < 2^r`), el bit `k + j` de la Ecuación SAT es la evaluación de
`F` en `assignOf n (k + j)` y esa asignación coincide en sus `n − r` primeras coordenadas
con `assignOf n k`: los `2^r` bits del bloque son la tabla de verdad de la función residual
sobre el subcubo con las `n − r` primeras coordenadas fijas. -/
theorem bit_block {n : Nat} (F : CNF n) {k j r : Nat} (hk : k % 2 ^ r = 0) (hj : j < 2 ^ r)
    (hkn : k + j < 2 ^ n) :
    (mask n (falsifies F)).testBit (k + j) = falsifies F (assignOf n (k + j))
      ∧ ∀ i : Fin n, i.val < n - r → assignOf n (k + j) i = assignOf n k i :=
  ⟨bit_query n F hkn, fun i hi => assignOf_block hk hj i hi⟩

end Riveros.SAT
