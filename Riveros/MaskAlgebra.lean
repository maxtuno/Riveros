import Riveros.Cubes

/-!
# P2.5(c) — Álgebra de la máscara: complemento y recursión de Thue–Morse

Fuente: O. Riveros, *Conexiones SAT–COVERTRACE* §5, Teorema 5.2 (b)(c);
*COVERTRACE-SAT: subcubos disjuntos* §6.1 (fragmentación de la paridad).

Resultados:

- `powSum_range`: `powSum (range m) = 2^m − 1`.
- `powSum_le_two_pow_sub_one`: cota de una suma de potencias sin repeticiones.
- `powSum_congr_set`: `powSum` depende solo del conjunto de exponentes (si no hay
  repeticiones).
- **`mask_true`**: la máscara del predicado constante `true` es `2^{2^n} − 1`.
- **`mask_add_not`** y **`mask_not`**: `mask p + mask ¬p = 2^{2^n} − 1`, es decir
  `mask ¬p = (2^{2^n} − 1) − mask p` (complemento bit a bit en la ventana de `2^n` bits).
- **`parityMask_succ`** (Teorema 5.2(c)): recursión del número de Thue–Morse,
  `S_{n+1} = S_n + 2^{2^n}·(2^{2^n} − 1 − S_n)`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Sumas de potencias: `range` y conteo de conjuntos -/

/-- Si `l` no tiene repeticiones y todos sus exponentes son `< m`, entonces
`powSum l ≤ 2^m − 1`. -/
theorem powSum_le_two_pow_sub_one (l : List Nat) (hl : l.Nodup) (m : Nat)
    (h : ∀ e ∈ l, e < m) : powSum l ≤ 2 ^ m - 1 := by
  apply Nat.le_of_testBit
  intro i hi
  rw [testBit_powSum l hl] at hi
  have himem : i ∈ l := of_decide_eq_true hi
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (h i himem)

/-- `powSum (range m) = 2^m − 1`. -/
theorem powSum_range (m : Nat) : powSum (List.range m) = 2 ^ m - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_powSum (List.range m) List.nodup_range, Nat.testBit_two_pow_sub_one]
  simp [List.mem_range]

/-- Dos listas sin repeticiones con los mismos elementos tienen la misma `powSum`. -/
theorem powSum_congr_set (l₁ l₂ : List Nat) (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h : ∀ e, e ∈ l₁ ↔ e ∈ l₂) : powSum l₁ = powSum l₂ := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_powSum l₁ h₁, testBit_powSum l₂ h₂]
  by_cases hj : j ∈ l₁
  · rw [decide_eq_true hj, decide_eq_true ((h j).mp hj)]
  · rw [decide_eq_false hj, decide_eq_false (fun h2 => hj ((h j).mpr h2))]

/-! ## La máscara del predicado constante `true` -/

/-- **Complemento de la ventana**: `mask n (fun _ => true) = 2^{2^n} − 1`. -/
theorem mask_true (n : Nat) : mask n (fun _ => true) = 2 ^ (2 ^ n) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_sub_one]
  cases hbit : (mask n (fun _ => true)).testBit j with
  | true =>
      rw [mask_testBit_exists n (fun _ => true) j] at hbit
      obtain ⟨a, rfl, _⟩ := hbit
      exact (decide_eq_true (pos_lt n a)).symm
  | false =>
      have hneg : ¬ j < 2 ^ n := by
        intro hj
        obtain ⟨a, ha⟩ := pos_surj n j hj
        have ht : (mask n (fun _ => true)).testBit j = true := by
          rw [mask_testBit_exists n (fun _ => true) j]
          exact ⟨a, ha, rfl⟩
        rw [hbit] at ht
        exact Bool.noConfusion ht
      rw [decide_eq_false hneg]

/-! ## El complemento de un predicado: `mask ¬p = (2^{2^n} − 1) − mask p` -/

/-- Las listas de posiciones de `p` y de `¬p` particionan `range (2^n)`, luego sus
sumas de potencias suman `2^{2^n} − 1`. -/
theorem mask_add_not (n : Nat) (p : Assignment n → Bool) :
    mask n p + mask n (fun a => !p a) = 2 ^ (2 ^ n) - 1 := by
  have hndL : (((allAssignments n).filter p).map (fun a => pos a)).Nodup :=
    nodup_mask_exponents n p
  have hndL' : (((allAssignments n).filter (fun a => !p a)).map (fun a => pos a)).Nodup :=
    nodup_mask_exponents n (fun a => !p a)
  have hmem : ∀ e, e ∈ ((allAssignments n).filter p).map (fun a => pos a)
        ++ ((allAssignments n).filter (fun a => !p a)).map (fun a => pos a)
      ↔ e ∈ List.range (2 ^ n) := by
    intro e
    rw [List.mem_append, List.mem_range]
    constructor
    · intro h
      rcases h with h | h <;> (
        rw [List.mem_map] at h
        obtain ⟨a, _, rfl⟩ := h
        exact pos_lt n a)
    · intro he
      obtain ⟨a, ha⟩ := pos_surj n e he
      cases hp : p a with
      | true =>
          exact Or.inl (List.mem_map.mpr
            ⟨a, List.mem_filter.mpr ⟨mem_allAssignments n a, hp⟩, ha⟩)
      | false =>
          exact Or.inr (List.mem_map.mpr
            ⟨a, List.mem_filter.mpr ⟨mem_allAssignments n a, by simp [hp]⟩, ha⟩)
  have hnd : (((allAssignments n).filter p).map (fun a => pos a)
        ++ ((allAssignments n).filter (fun a => !p a)).map (fun a => pos a)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hndL, hndL', ?_⟩
    intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    have hab : a = b := pos_inj n a b (hxy.trans hby.symm)
    rw [hab] at ha
    rw [List.mem_filter] at ha hb
    have hpa : p b = true := ha.2
    have hpb : (!p b) = true := hb.2
    simp [hpa] at hpb
  have h := powSum_congr_set _ _ hnd List.nodup_range hmem
  rw [powSum_range, powSum_append] at h
  exact h

/-- **Complemento exacto**: `mask n (¬p) = (2^{2^n} − 1) − mask n p`. -/
theorem mask_not (n : Nat) (p : Assignment n → Bool) :
    mask n (fun a => !p a) = 2 ^ (2 ^ n) - 1 - mask n p := by
  have h := mask_add_not n p
  have hZ : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_two_pow
  omega

/-! ## P2.5(c): recursión del número de Thue–Morse -/

/-- **Teorema 5.2(c)**: recursión del entero de la paridad. Con
`S_n = mask n (falsifies (parityCNF n))`:

  `S_{n+1} = S_n + 2^{2^n} · (2^{2^n} − 1 − S_n)`.

Interpretación: el bloque alto (`x_1 = 1`) invierte la paridad, luego su máscara es
el complemento de `S_n` en la ventana de `2^n` bits, desplazada en `2^{2^n}`. -/
theorem parityMask_succ (n : Nat) :
    mask (n + 1) (falsifies (parityCNF (n + 1)))
      = mask n (falsifies (parityCNF n))
        + 2 ^ (2 ^ n) * (2 ^ (2 ^ n) - 1 - mask n (falsifies (parityCNF n))) := by
  rw [mask_succ]
  have h1 : (fun a : Assignment n => falsifies (parityCNF (n + 1)) (consAssign false a))
      = (fun a => falsifies (parityCNF n) a) := by
    funext a
    rw [falsifies_parityCNF, parity_consAssign_false, ← falsifies_parityCNF]
  have h2 : (fun a : Assignment n => falsifies (parityCNF (n + 1)) (consAssign true a))
      = (fun a => !falsifies (parityCNF n) a) := by
    funext a
    rw [falsifies_parityCNF, parity_consAssign_true, ← falsifies_parityCNF]
  rw [h1, h2, mask_not]

/-- Casos base de la recursión, verificados por evaluación:
`S_0 = 0`, `S_1 = 2`, `S_2 = 6`, `S_3 = 150`. -/
example : mask 0 (falsifies (parityCNF 0)) = 0 := by decide

example : mask 1 (falsifies (parityCNF 1)) = 2 := by decide

example : mask 2 (falsifies (parityCNF 2)) = 6 := by decide

example : mask 3 (falsifies (parityCNF 3)) = 150 := by decide

/-- La recursión, evaluada en `n = 2`: `S_3 = S_2 + 2^4·(2^4 − 1 − S_2) = 6 + 16·9`. -/
example : (6 : Nat) + 2 ^ (2 ^ 2) * (2 ^ (2 ^ 2) - 1 - 6) = 150 := by decide

/-- `mask_true` y `mask_not` evaluados en `n = 2`:
`mask 2 true = 15`, y `mask 2 p = 6` tiene complemento `9`. -/
example : mask 2 (fun _ => true) = 15 := by decide

example : mask 2 (fun a => !(falsifies (parityCNF 2) a)) = 9 := by decide

end Riveros.SAT
