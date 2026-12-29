import Riveros.ClauseMask

/-!
# F2 — Paridad y número de Thue–Morse

Fuentes: O. Riveros,
- *Conexiones SAT–COVERTRACE* §5 (Lema 5.1, Teorema 5.2),
- *COVERTRACE-SAT: subcubos disjuntos* §6.1 (Lema 6.1).

Contenido: la paridad `parity` (XOR de las coordenadas), el puente
`popcnt (pos a) = hw a`, el número de Thue–Morse `thue k = par (popcnt k)`, la
propiedad de volteo (Lema 5.1), la biyección `pos`, la CNF de la paridad `parityCNF`,
el Teorema 5.2(a) (el entero es Thue–Morse) y el 5.2(b) (`popcnt S_n = 2^{n-1}`).

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## XOR sobre `Fin n` y paridad de una asignación -/

/-- XOR de un vector booleano de `n` bits. -/
def xorFold : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f 0 ^^ xorFold n (fun i => f i.succ)

/-- Paridad de una asignación: `par(x) = x_1 ⊕ ⋯ ⊕ x_n`. -/
def parity {n : Nat} (a : Assignment n) : Bool := xorFold n a

theorem parity_consAssign (b : Bool) {n : Nat} (a : Assignment n) :
    parity (consAssign b a) = (b ^^ parity a) := rfl

theorem parity_consAssign_false {n : Nat} (a : Assignment n) :
    parity (consAssign false a) = parity a := by
  rw [parity_consAssign]; cases parity a <;> rfl

theorem parity_consAssign_true {n : Nat} (a : Assignment n) :
    parity (consAssign true a) = !parity a := by
  rw [parity_consAssign]; cases parity a <;> rfl

/-! ## Peso de Hamming de la asignación y de su posición -/

/-- Exponentes de los bits a 1 de una asignación: `{n-1-i : a i = true}`. -/
def ones : (n : Nat) → Assignment n → List Nat
  | 0, _ => []
  | n + 1, a => (if a 0 then [n] else []) ++ ones n (fun i => a i.succ)

/-- Peso de Hamming de la asignación. -/
def hw (n : Nat) (a : Assignment n) : Nat := (ones n a).length

/-- Caracterización de `ones` por coordenadas. -/
theorem mem_ones_iff : (n : Nat) → (a : Assignment n) → (e : Nat) →
    (e ∈ ones n a ↔ ∃ i : Fin n, a i = true ∧ e = n - (i.val + 1))
  | 0, a, e => by
      constructor
      · intro h; cases h
      · rintro ⟨i, _⟩; exact i.elim0
  | n + 1, a, e => by
      have ih := mem_ones_iff n (fun i => a i.succ)
      show (e ∈ (if a 0 then [n] else []) ++ ones n (fun i => a i.succ)) ↔ _
      have hmem : e ∈ (if a 0 then [n] else []) ++ ones n (fun i => a i.succ)
          ↔ (a 0 = true ∧ e = n) ∨ e ∈ ones n (fun i => a i.succ) := by
        rw [List.mem_append]
        constructor
        · rintro (h | h)
          · cases h0 : a 0 with
            | false => simp [h0] at h
            | true =>
                refine Or.inl ⟨rfl, ?_⟩
                simpa [h0] using h
          · exact Or.inr h
        · rintro (⟨h0, rfl⟩ | h)
          · left
            rw [if_pos h0]
            simp
          · exact Or.inr h
      rw [hmem, ih]
      constructor
      · rintro (⟨h0, rfl⟩ | ⟨i, hi, rfl⟩)
        · refine ⟨0, h0, ?_⟩
          simp
        · refine ⟨i.succ, hi, ?_⟩
          have hlt := i.isLt
          have hv : (i.succ : Fin (n + 1)).val = i.val + 1 := Fin.val_succ i
          rw [hv]
          omega
      · rintro ⟨i, hi, he⟩
        have hex : ∃ k : Fin (n + 1), a k = true ∧ e = n + 1 - (k.val + 1) :=
          ⟨i, hi, he⟩
        rcases Fin.exists_fin_succ.mp hex with h | ⟨j, hj, hej⟩
        · left
          refine ⟨h.1, ?_⟩
          have h2 := h.2
          simp at h2
          omega
        · right
          refine ⟨j, hj, ?_⟩
          have hlt := j.isLt
          have hv : (j.succ : Fin (n + 1)).val = j.val + 1 := Fin.val_succ j
          rw [hv] at hej
          omega

theorem pos_eq_powSum_ones : (n : Nat) → (a : Assignment n) →
    pos a = powSum (ones n a)
  | 0, a => rfl
  | n + 1, a => by
      have ih := pos_eq_powSum_ones n (fun i => a i.succ)
      show (if a 0 then 2 ^ n else 0) + pos (fun i => a i.succ)
        = powSum ((if a 0 then [n] else []) ++ ones n (fun i => a i.succ))
      rw [ih, powSum_append]
      cases a 0 <;> simp [powSum]

theorem ones_lt : (n : Nat) → (a : Assignment n) → ∀ e ∈ ones n a, e < n
  | 0, _, e, h => by cases h
  | n + 1, a, e, h => by
      have ih := ones_lt n (fun i => a i.succ)
      have h' : e ∈ (if a 0 then [n] else []) ++ ones n (fun i => a i.succ) := h
      cases h0 : a 0 with
      | false =>
          have h2 : e ∈ ones n (fun i => a i.succ) := by
            rw [h0] at h'
            simpa using h'
          have := ih e h2; omega
      | true =>
          have h2 : e = n ∨ e ∈ ones n (fun i => a i.succ) := by
            rw [h0] at h'
            simpa using h'
          rcases h2 with h1 | h3
          · omega
          · have := ih e h3; omega

theorem ones_nodup : (n : Nat) → (a : Assignment n) → (ones n a).Nodup
  | 0, _ => List.nodup_nil
  | n + 1, a => by
      have ih := ones_nodup n (fun i => a i.succ)
      show ((if a 0 then [n] else []) ++ ones n (fun i => a i.succ)).Nodup
      cases h0 : a 0 with
      | false =>
          show (ones n (fun i => a i.succ)).Nodup
          exact ih
      | true =>
          show ([n] ++ ones n (fun i => a i.succ)).Nodup
          rw [List.singleton_append, List.nodup_cons]
          exact ⟨fun hmem => by have := ones_lt n (fun i => a i.succ) n hmem; omega, ih⟩

/-- **Puente**: el peso de Hamming del entero `pos a` es el de `a`. -/
theorem popcnt_pos : (n : Nat) → (a : Assignment n) → popcnt (pos a) = hw n a
  | n, a => by
      rw [pos_eq_powSum_ones n a, popcnt_powSum _ (ones_nodup n a)]
      rfl

theorem hw_consAssign (b : Bool) {n : Nat} (a : Assignment n) :
    hw (n + 1) (consAssign b a) = (if b then 1 else 0) + hw n a := by
  show ((if b then [n] else []) ++ ones n a).length = _
  rw [List.length_append]
  cases b <;> simp [hw]

/-- El bit `n-1-i` de `pos a` es `a i`. -/
theorem testBit_pos : (n : Nat) → (a : Assignment n) → (i : Fin n) →
    (pos a).testBit (n - (i.val + 1)) = a i
  | n, a, i => by
      rw [pos_eq_powSum_ones n a, testBit_powSum _ (ones_nodup n a)]
      have hmem : (n - (i.val + 1) ∈ ones n a) ↔ a i = true := by
        rw [mem_ones_iff]
        constructor
        · rintro ⟨j, hj, he⟩
          have hlt := j.isLt
          have hji : j.val = i.val := by omega
          rw [Fin.ext hji] at hj
          exact hj
        · intro hi
          exact ⟨i, hi, rfl⟩
      cases h : a i
      · rw [decide_eq_false_iff_not.mpr (by simp [hmem, h])]
      · rw [decide_eq_true_eq.mpr (hmem.mpr h)]

/-! ## Paridad numérica y número de Thue–Morse -/

/-- `par m = m mod 2` como booleano. -/
def par (m : Nat) : Bool := m % 2 == 1

theorem par_succ (m : Nat) : par (m + 1) = !par m := by
  have h : (m + 1) % 2 = (m % 2 + 1) % 2 := by
    have hh := Nat.add_mod m 1 2
    simpa using hh
  have hcases := Nat.mod_two_eq_zero_or_one m
  unfold par
  rcases hcases with hc | hc <;> rw [h, hc] <;> decide

/-- La paridad de una asignación es la paridad de su peso de Hamming. -/
theorem parity_eq_par_hw : (n : Nat) → (a : Assignment n) → parity a = par (hw n a)
  | 0, _ => rfl
  | n + 1, a => by
      have ih := parity_eq_par_hw n (fun i => a i.succ)
      have hh : hw (n + 1) a = (if a 0 then 1 else 0) + hw n (fun i => a i.succ) := by
        have h1 := hw_consAssign (a 0) (fun i : Fin n => a i.succ)
        rwa [consAssign_eta] at h1
      show (a 0 ^^ parity (fun i => a i.succ)) = par (hw (n + 1) a)
      rw [hh, ih]
      cases a 0 with
      | false => simp [par]
      | true =>
          have hx : (true ^^ par (hw n (fun i => a i.succ)))
              = !par (hw n (fun i => a i.succ)) := by
            cases par (hw n (fun i => a i.succ)) <;> rfl
          have hone : (if (true = true) then (1 : Nat) else 0) = 1 := by simp
          rw [hx, hone, Nat.add_comm, par_succ]

/-- Número de Thue–Morse: `t(k) = par (popcnt k)`. -/
def thue (k : Nat) : Bool := par (popcnt k)

/-- **Lema 5.1 (base)**: en la posición de una asignación, Thue–Morse es su paridad. -/
theorem thue_pos (n : Nat) (a : Assignment n) : thue (pos a) = parity a := by
  rw [thue, popcnt_pos n a, parity_eq_par_hw n a]

/-- Si el bit `e` de `x` es 1, entonces `e < x + 1`. -/
theorem lt_succ_of_testBit (x e : Nat) (h : x.testBit e = true) : e < x + 1 := by
  by_cases hge : 2 ^ e ≤ x
  · have h2 : e < 2 ^ e := Nat.lt_two_pow_self
    omega
  · have hxj : x < 2 ^ e := by omega
    rw [Nat.testBit_lt_two_pow hxj] at h
    exact absurd h (by decide)

/-! ## Volteo de un bit: `x ^^^ 2^e` -/

theorem testBit_xor_two_pow (x e : Nat) (h : x.testBit e = false) :
    x ^^^ 2 ^ e = x + 2 ^ e := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow, testBit_add_two_pow x e h j]
  by_cases hj : j = e
  · subst hj; simp [h]
  · have hne : e ≠ j := fun hh => hj hh.symm
    simp [hj, hne]

theorem add_two_pow_xor_two_pow (x e : Nat) (h : x.testBit e = false) :
    (x + 2 ^ e) ^^^ 2 ^ e = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow, testBit_add_two_pow x e h j]
  by_cases hj : j = e
  · subst hj; simp [h]
  · have hne : e ≠ j := fun hh => hj hh.symm
    simp [hj, hne]

/-! ## `popcnt` como lista de exponentes -/

/-- Exponentes de los bits a 1 de `x`. -/
def exps (x : Nat) : List Nat := (List.range (x + 1)).filter (fun j => x.testBit j)

theorem exps_nodup (x : Nat) : (exps x).Nodup :=
  List.Pairwise.filter _ (List.nodup_range)

theorem mem_exps {x j : Nat} : j ∈ exps x ↔ j < x + 1 ∧ x.testBit j = true := by
  simp [exps, List.mem_filter, List.mem_range]

theorem popcnt_eq_exps (x : Nat) : popcnt x = (exps x).length := by
  show List.countP (fun j => x.testBit j) (List.range (x + 1))
      = ((List.range (x + 1)).filter (fun j => x.testBit j)).length
  rw [← List.countP_eq_length_filter]

theorem exps_powSum (x : Nat) : x = powSum (exps x) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_powSum _ (exps_nodup x)]
  cases hb : x.testBit j with
  | true =>
      have hmem : j ∈ exps x := mem_exps.mpr ⟨lt_succ_of_testBit x j hb, hb⟩
      rw [decide_eq_true_eq.mpr hmem]
  | false =>
      have hnotmem : j ∉ exps x := by
        rw [mem_exps]; simp [hb]
      rw [decide_eq_false_iff_not.mpr hnotmem]

/-- Voltear un bit a 0 lo enciende: `popcnt` sube en 1. -/
theorem popcnt_xor_two_pow_of_false (x e : Nat) (h : x.testBit e = false) :
    popcnt (x ^^^ 2 ^ e) = popcnt x + 1 := by
  rw [testBit_xor_two_pow x e h]
  have hnotmem : e ∉ exps x := by rw [mem_exps]; simp [h]
  have hnd : (e :: exps x).Nodup := List.nodup_cons.mpr ⟨hnotmem, exps_nodup x⟩
  have hpow : x + 2 ^ e = powSum (e :: exps x) := by
    rw [powSum_cons, ← exps_powSum x, Nat.add_comm]
  rw [hpow, popcnt_powSum _ hnd, List.length_cons, popcnt_eq_exps x]

/-- Voltear un bit a 1 lo apaga: `popcnt` baja en 1. -/
theorem popcnt_xor_two_pow_of_true (x e : Nat) (h : x.testBit e = true) :
    popcnt (x ^^^ 2 ^ e) + 1 = popcnt x := by
  have hbit : (x ^^^ 2 ^ e).testBit e = false := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow, h]; simp
  have hxx : (x ^^^ 2 ^ e) ^^^ 2 ^ e = x := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_xor, Nat.testBit_two_pow]
    cases x.testBit j <;> by_cases hj : j = e <;> simp [hj]
  have h1 := popcnt_xor_two_pow_of_false (x ^^^ 2 ^ e) e hbit
  rw [hxx] at h1
  omega

/-- **Lema 5.1 (en el lenguaje de bits)**: `t(k ⊕ 2^j) = 1 − t(k)`. -/
theorem thue_xor (x e : Nat) : thue (x ^^^ 2 ^ e) = !thue x := by
  cases hb : x.testBit e with
  | false =>
      show par (popcnt (x ^^^ 2 ^ e)) = !par (popcnt x)
      rw [popcnt_xor_two_pow_of_false x e hb]
      exact par_succ (popcnt x)
  | true =>
      have h1 := popcnt_xor_two_pow_of_true x e hb
      show par (popcnt (x ^^^ 2 ^ e)) = !par (popcnt x)
      rw [← h1, par_succ]
      simp

/-! ## Volteo de una coordenada de la asignación -/

/-- Voltea la coordenada `i` de la asignación. -/
def flipAt {n : Nat} (i : Fin n) (a : Assignment n) : Assignment n :=
  fun j => if j = i then !a j else a j

/-- `finSum` con un valor cambiado en una coordenada. -/
theorem finSum_update : (n : Nat) → (i : Fin n) → (f : Fin n → Nat) → (c : Nat) →
    finSum n (fun j => if j = i then c else f j) + f i = finSum n f + c
  | 0, i, _, _ => i.elim0
  | n + 1, i, f, c => by
      cases i using Fin.cases with
      | zero =>
          show ((if (0 : Fin (n + 1)) = 0 then c else f 0)
                + finSum n (fun j => if (j.succ : Fin (n + 1)) = 0 then c else f j.succ))
                + f 0
              = (f 0 + finSum n (fun j : Fin n => f j.succ)) + c
          have hsucc0 : ∀ j : Fin n, ¬ ((j.succ : Fin (n + 1)) = 0) :=
            fun j => Fin.succ_ne_zero j
          simp [hsucc0]
          omega
      | succ k =>
          show ((if (0 : Fin (n + 1)) = k.succ then c else f 0)
                + finSum n (fun j => if (j.succ : Fin (n + 1)) = k.succ then c else f j.succ))
                + f k.succ
              = (f 0 + finSum n (fun j : Fin n => f j.succ)) + c
          have h0 : ¬ ((0 : Fin (n + 1)) = k.succ) :=
            fun h => Fin.succ_ne_zero k h.symm
          rw [if_neg h0]
          simp only [Fin.succ_inj]
          have ih := finSum_update n k (fun j : Fin n => f j.succ) c
          omega

/-- Voltear una coordenada a 1 sube `pos` en `2^{n-1-i}`. -/
theorem pos_flipAt_false {n : Nat} (i : Fin n) (a : Assignment n) (h : a i = false) :
    pos (flipAt i a) = pos a + 2 ^ (n - (i.val + 1)) := by
  rw [pos_eq_sum, pos_eq_sum]
  have hupd : (fun j : Fin n => (if flipAt i a j then (1 : Nat) else 0) * 2 ^ (n - (j.val + 1)))
      = (fun j => if j = i then 2 ^ (n - (i.val + 1))
                  else (if a j then 1 else 0) * 2 ^ (n - (j.val + 1))) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [flipAt, h]
    · simp [flipAt, hj]
  rw [hupd]
  have hfi : (if a i then (1 : Nat) else 0) * 2 ^ (n - (i.val + 1)) = 0 := by
    rw [h]; simp
  have hup := finSum_update n i
    (fun j : Fin n => (if a j then 1 else 0) * 2 ^ (n - (j.val + 1))) (2 ^ (n - (i.val + 1)))
  rw [hfi] at hup
  omega

/-- Voltear una coordenada a 0 baja `pos` en `2^{n-1-i}`. -/
theorem pos_flipAt_true {n : Nat} (i : Fin n) (a : Assignment n) (h : a i = true) :
    pos (flipAt i a) + 2 ^ (n - (i.val + 1)) = pos a := by
  rw [pos_eq_sum, pos_eq_sum]
  have hupd : (fun j : Fin n => (if flipAt i a j then (1 : Nat) else 0) * 2 ^ (n - (j.val + 1)))
      = (fun j => if j = i then 0
                  else (if a j then 1 else 0) * 2 ^ (n - (j.val + 1))) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [flipAt, h]
    · simp [flipAt, hj]
  rw [hupd]
  have hfi : (if a i then (1 : Nat) else 0) * 2 ^ (n - (i.val + 1))
      = 2 ^ (n - (i.val + 1)) := by
    rw [h]; simp
  have hup := finSum_update n i
    (fun j : Fin n => (if a j then 1 else 0) * 2 ^ (n - (j.val + 1))) 0
  rw [hfi] at hup
  omega

/-- **Coherencia pos–volteo**: voltear la coordenada `i` voltea el bit `n-1-i` de `pos`. -/
theorem pos_flipAt : (n : Nat) → (i : Fin n) → (a : Assignment n) →
    pos (flipAt i a) = pos a ^^^ 2 ^ (n - (i.val + 1))
  | n, i, a => by
      by_cases h : a i = true
      · have hbit : (pos (flipAt i a)).testBit (n - (i.val + 1)) = false := by
          rw [testBit_pos n (flipAt i a) i]
          have hf : flipAt i a i = !a i := by simp [flipAt]
          rw [hf, h]
          simp
        rw [← pos_flipAt_true i a h]
        exact (add_two_pow_xor_two_pow _ _ hbit).symm
      · have hf : a i = false := by cases hh : a i <;> simp_all
        rw [pos_flipAt_false i a hf]
        exact (testBit_xor_two_pow (pos a) _ (by rw [testBit_pos n a i, hf])).symm

/-- **Lema 5.1 (en el lenguaje de asignaciones)**: voltear una coordenada invierte la
paridad. -/
theorem parity_flipAt {n : Nat} (i : Fin n) (a : Assignment n) :
    parity (flipAt i a) = !parity a := by
  rw [← thue_pos n (flipAt i a), pos_flipAt n i a, thue_xor, thue_pos n a]

/-! ## P2.2 — La CNF de la paridad y el número de Thue–Morse -/

/-- La posición binaria es sobreyectiva sobre `[0, 2^n)`. -/
theorem pos_surj : (n : Nat) → (k : Nat) → k < 2 ^ n → ∃ a : Assignment n, pos a = k
  | 0, k, hk => ⟨fun i => i.elim0, by show (0 : Nat) = k; omega⟩
  | n + 1, k, hk => by
      by_cases h : k < 2 ^ n
      · obtain ⟨a, ha⟩ := pos_surj n k h
        refine ⟨consAssign false a, ?_⟩
        rw [pos_consAssign, ha]
        have hzero : (if false then (2 : Nat) ^ n else 0) = 0 := by simp
        rw [hzero, Nat.zero_add]
      · have hk' : k - 2 ^ n < 2 ^ n := by
          have h := hk
          rw [Nat.pow_succ, Nat.mul_two] at h
          omega
        obtain ⟨a, ha⟩ := pos_surj n (k - 2 ^ n) hk'
        refine ⟨consAssign true a, ?_⟩
        rw [pos_consAssign, ha]
        have hone : (if true then (2 : Nat) ^ n else 0) = 2 ^ n := by simp
        rw [hone]
        omega

/-- Cláusula de ancho `n` falsificada únicamente por `a` (Cor. 6.3 de la Parte I):
`C_a = ⋁_{i : a_i = 0} x_i ∨ ⋁_{i : a_i = 1} ¬x_i`. -/
def pointClause {n : Nat} (a : Assignment n) : Clause n :=
  fun i => some (if a i then .neg else .pos)

/-- `pointClause a` solo es falsa en `a`. -/
theorem clauseFalse_pointClause {n : Nat} (a b : Assignment n) :
    clauseFalse (pointClause a) b = true ↔ b = a := by
  rw [clauseFalse_eq_true]
  constructor
  · intro h
    funext i
    have hi := h i (if a i then .neg else .pos) rfl
    cases hai : a i <;> cases hbi : b i
    · rfl
    · simp [pointClause, hai, hbi, litFalse] at hi
    · simp [pointClause, hai, hbi, litFalse] at hi
    · rfl
  · intro hb i s hs
    have hs' : s = (if a i then .neg else .pos) := by
      have h2 : some (if a i then .neg else .pos) = some s := hs
      exact (Option.some.inj h2).symm
    subst hs'
    rw [← hb]
    cases b i <;> simp [litFalse]

/-- Asignaciones de paridad impar `O_n`. -/
def oddAssignments (n : Nat) : List (Assignment n) :=
  (allAssignments n).filter (fun a => parity a)

/-- CNF de la paridad: una cláusula de ancho `n` por cada asignación impar. -/
def parityCNF (n : Nat) : CNF n := (oddAssignments n).map pointClause

/-- **Cor. 6.3**: `U(F_n) = O_n`, es decir `F_n` es falsificada exactamente por las
asignaciones de paridad impar. -/
theorem falsifies_parityCNF {n : Nat} (b : Assignment n) :
    falsifies (parityCNF n) b = parity b := by
  apply bool_eq_of_iff
  rw [falsifies_eq_true]
  constructor
  · rintro ⟨C, hC, hfalse⟩
    rw [parityCNF, List.mem_map] at hC
    obtain ⟨a, ha, rfl⟩ := hC
    have hba : b = a := (clauseFalse_pointClause a b).mp hfalse
    rw [hba]
    exact (List.mem_filter.mp ha).2
  · intro hb
    refine ⟨pointClause b, ?_, (clauseFalse_pointClause b b).mpr rfl⟩
    rw [parityCNF, List.mem_map]
    exact ⟨b, List.mem_filter.mpr ⟨mem_allAssignments n b, hb⟩, rfl⟩

/-- **Teorema 5.2(a)**: el bit `k` de `S(F_n)` es el número de Thue–Morse `t(k)`. -/
theorem testBit_parityMask {n k : Nat} (hk : k < 2 ^ n) :
    (mask n (falsifies (parityCNF n))).testBit k = thue k := by
  obtain ⟨a, ha⟩ := pos_surj n k hk
  have hbit := satEquation_bit (parityCNF n) a
  rw [ha] at hbit
  rw [hbit, falsifies_parityCNF]
  have hp := thue_pos n a
  rw [ha] at hp
  exact hp.symm

/-! ## P2.5 — El peso de Hamming del entero de la paridad -/

/-- `|O_{n+1}| = 2^n`. -/
theorem satCount_parity_succ (n : Nat) : satCount (n + 1) parity = 2 ^ n := by
  have hsplit : satCount (n + 1) parity
      = satCount n parity + satCount n (fun a => !parity a) := by
    show (List.filter (fun a : Assignment (n + 1) => parity a)
        (allAssignments (n + 1))).length = _
    show (List.filter (fun a : Assignment (n + 1) => parity a)
        (((allAssignments n).map (consAssign false))
          ++ ((allAssignments n).map (consAssign true)))).length = _
    rw [List.filter_append, List.filter_map, List.filter_map, List.length_append,
      List.length_map, List.length_map]
    have h1 : (List.filter ((fun a : Assignment (n + 1) => parity a) ∘ consAssign false)
          (allAssignments n)) = List.filter (fun a : Assignment n => parity a) (allAssignments n) := by
      apply List.filter_congr
      intro a _
      exact parity_consAssign_false a
    have h2 : (List.filter ((fun a : Assignment (n + 1) => parity a) ∘ consAssign true)
          (allAssignments n)) = List.filter (fun a : Assignment n => !parity a) (allAssignments n) := by
      apply List.filter_congr
      intro a _
      exact parity_consAssign_true a
    rw [h1, h2]
    rfl
  rw [hsplit, Nat.add_comm]
  exact satCount_add_complement parity

/-- `|O_n| = 2^{n-1}` para `n ≥ 1`. -/
theorem satCount_parity {n : Nat} (hn : 1 ≤ n) : satCount n parity = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [satCount_parity_succ]
  simp

/-- **Teorema 5.2(b)**: `popcnt S_n = 2^{n-1}`, que coincide con `χ⊔(O_n)` (Thm 6.2). -/
theorem popcnt_parityMask {n : Nat} (hn : 1 ≤ n) :
    popcnt (mask n (falsifies (parityCNF n))) = 2 ^ (n - 1) := by
  rw [popcnt_mask]
  have h : satCount n (fun a : Assignment n => falsifies (parityCNF n) a)
      = satCount n parity := by
    unfold satCount
    congr 1
    apply List.filter_congr
    intro a _
    exact falsifies_parityCNF a
  rw [h]
  exact satCount_parity hn

/-- `S(F_0) = 0`: no hay asignaciones impares sobre 0 variables. -/
example : mask 0 (falsifies (parityCNF 0)) = 0 := by decide

end Riveros.SAT
