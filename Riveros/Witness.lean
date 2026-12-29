import Riveros.AddCube

/-!
# P3.3 — Extracción de testigo (Prop. 4.2) y coste del compilador (Prop. 5.2)

Fuente: O. Riveros, *COVERTRACE-SAT: compilación por subcubos disjuntos*, Parte I,
§4.1 (Prop. 4.2: extracción voraz de testigo) y §5 (Def. 5.1, Prop. 5.2: cotas
parametrizadas en fragmentación).

Convenciones: `Pat n := Fin n → Option Bool` es una asignación parcial (patrón) y `Q(ρ)`
su subcubo. Se define el conteo exacto de puntos cubiertos dentro de `Q(ρ)`:

  `covCount n U ρ = |Cov(U) ∩ Q(ρ)|`

Contenido:

- `covCount_le_pow`: `covCount n U ρ ≤ 2^{freeCount n ρ}`.
- **`covCount_split`**: si `ρ i = none`, `covCount n U ρ = covCount n U (fixAt i ρ false)
  + covCount n U (fixAt i ρ true)`; los dos subcubos particionan `Q(ρ)`.
- `freeCount_fixAt`: fijar una coordenada libre baja `freeCount` en 1.
- **`gstep_spec`**: el paso voraz preserva el invariante `covCount < 2^{freeCount}`.
- **`witness_not_cov_disj`**: si `volSum n U < 2^n`, el testigo `witness n U` no está
  cubierto.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-- Asignación parcial (patrón de subcubo). -/
abbrev Pat (n : Nat) := Fin n → Option Bool

/-- Patrón sin coordenadas fijadas (`Q = {0,1}^n`). -/
abbrev emptyPat (n : Nat) : Pat n := fun _ => none

/-- Conteo exacto: `c(ρ) = |Cov(U) ∩ Q(ρ)|`. -/
def covCount (n : Nat) (U : List (Pat n)) (ρ : Pat n) : Nat :=
  satCount n (fun a => cov n U a && inCube ρ a)

/-! ## Lemas básicos -/

theorem length_filter_le_cons {α : Type} (p : α → Bool) (x : α) (t : List α) :
    (t.filter p).length ≤ ((x :: t).filter p).length := by
  cases hp : p x
  · have h1 : List.filter p (x :: t) = List.filter p t :=
      List.filter_cons_of_neg (by simp [hp])
    rw [h1]
    exact Nat.le_refl _
  · have h1 : List.filter p (x :: t) = x :: List.filter p t :=
      List.filter_cons_of_pos (by simp [hp])
    rw [h1, List.length_cons]
    omega

/-- Un filtro contenido en otro es más corto. -/
theorem length_filter_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a, q a = true → p a = true) : (l.filter q).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
      cases hq : q x
      · have h1 : List.filter q (x :: t) = List.filter q t :=
          List.filter_cons_of_neg (by simp [hq])
        rw [h1]
        exact Nat.le_trans ih (length_filter_le_cons p x t)
      · have hpx : p x = true := h x hq
        have h1 : List.filter q (x :: t) = x :: List.filter q t :=
          List.filter_cons_of_pos (by simp [hq])
        have h2 : List.filter p (x :: t) = x :: List.filter p t :=
          List.filter_cons_of_pos (by simp [hpx])
        rw [h1, h2, List.length_cons, List.length_cons]
        omega

/-- `c(ρ)` nunca excede el volumen de `Q(ρ)`. -/
theorem covCount_le_pow (n : Nat) (U : List (Pat n)) (ρ : Pat n) :
    covCount n U ρ ≤ 2 ^ freeCount n ρ := by
  rw [covCount, ← satCount_inCube n ρ]
  exact length_filter_le_of_imp (allAssignments n) (inCube ρ)
    (fun a => cov n U a && inCube ρ a) (fun a h => (Bool.and_eq_true _ _).mp h |>.2)

theorem freeCount_emptyPat : (n : Nat) → freeCount n (fun _ : Fin n => none) = n
  | 0 => rfl
  | n + 1 => by
      show (if (none : Option Bool) = none then 1 else 0)
          + freeCount n (fun _ : Fin n => none) = n + 1
      rw [freeCount_emptyPat n]
      simp
      omega

/-- Si hay una coordenada libre, `freeCount ≥ 1`. -/
theorem freeCount_pos {n : Nat} {ρ : Pat n} {i : Fin n} (hi : ρ i = none) :
    1 ≤ freeCount n ρ := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
      cases i using Fin.cases with
      | zero =>
          show 1 ≤ (if ρ 0 = none then 1 else 0) + freeCount m (fun j => ρ j.succ)
          have h0 : ρ 0 = none := hi
          rw [h0]
          simp
      | succ k =>
          have hk : (fun j : Fin m => ρ j.succ) k = none := hi
          have := ih (ρ := fun j : Fin m => ρ j.succ) hk
          show 1 ≤ (if ρ 0 = none then 1 else 0) + freeCount m (fun j => ρ j.succ)
          omega

/-- Fijar una coordenada libre baja `freeCount` en 1. -/
theorem freeCount_fixAt {n : Nat} {ρ : Pat n} {i : Fin n} (hi : ρ i = none) (b : Bool) :
    freeCount n (fixAt i ρ b) = freeCount n ρ - 1 := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
      cases i using Fin.cases with
      | zero =>
          have htail : (fun j : Fin m => fixAt (0 : Fin (m + 1)) ρ b j.succ)
              = (fun j : Fin m => ρ j.succ) := by
            funext j
            exact fixAt_ne (i := 0) (j := j.succ)
              (fun h => Fin.succ_ne_zero j h) ρ b
          have h0 : fixAt (0 : Fin (m + 1)) ρ b 0 = some b := fixAt_self _ _ _
          show (if fixAt (0 : Fin (m + 1)) ρ b 0 = none then 1 else 0)
              + freeCount m (fun j => fixAt (0 : Fin (m + 1)) ρ b j.succ)
            = ((if ρ 0 = none then 1 else 0)
              + freeCount m (fun j => ρ j.succ)) - 1
          rw [h0, htail]
          have hnone : ρ 0 = none := hi
          rw [hnone]
          simp
      | succ k =>
          have htail : (fun j : Fin m => fixAt (k.succ : Fin (m + 1)) ρ b j.succ)
              = fixAt k (fun j : Fin m => ρ j.succ) b := by
            funext j
            simp only [fixAt, Fin.succ_inj]
          have h0 : fixAt (k.succ : Fin (m + 1)) ρ b 0 = ρ 0 :=
            fixAt_ne (i := k.succ) (j := 0) (fun h => Fin.succ_ne_zero k h.symm) ρ b
          have hi' : (fun j : Fin m => ρ j.succ) k = none := hi
          have ih' := ih (ρ := fun j : Fin m => ρ j.succ) hi'
          show (if fixAt (k.succ : Fin (m + 1)) ρ b 0 = none then 1 else 0)
              + freeCount m (fun j => fixAt (k.succ : Fin (m + 1)) ρ b j.succ)
            = ((if ρ 0 = none then 1 else 0)
              + freeCount m (fun j => ρ j.succ)) - 1
          rw [h0, htail, ih']
          have hfpos : 1 ≤ freeCount m (fun j : Fin m => ρ j.succ) := freeCount_pos hi'
          by_cases hz : ρ 0 = none
          · rw [if_pos hz]; omega
          · rw [if_neg hz]; omega

/-! ## Partición de `Q(ρ)` al fijar una coordenada libre -/

theorem inCube_fixAt_or {n : Nat} {ρ : Pat n} {i : Fin n} (hi : ρ i = none)
    (a : Assignment n) :
    inCube ρ a = true ↔
      (inCube (fixAt i ρ false) a = true ∨ inCube (fixAt i ρ true) a = true) := by
  have h1 := inCube_fixAt_iff hi false a
  have h2 := inCube_fixAt_iff hi true a
  constructor
  · intro h
    cases ha : a i
    · exact Or.inl (h1.mpr ⟨ha, h⟩)
    · exact Or.inr (h2.mpr ⟨ha, h⟩)
  · intro h
    rcases h with h | h
    · exact (h1.mp h).2
    · exact (h2.mp h).2

/-- **Partición**: fijar una coordenada libre parte `c(ρ)` en sus dos mitades. -/
theorem covCount_split {n : Nat} (U : List (Pat n)) {ρ : Pat n} {i : Fin n}
    (hi : ρ i = none) :
    covCount n U ρ
      = covCount n U (fixAt i ρ false) + covCount n U (fixAt i ρ true) := by
  have hor : ∀ a : Assignment n,
      inCube ρ a = (inCube (fixAt i ρ false) a || inCube (fixAt i ρ true) a) := by
    intro a
    apply bool_eq_of_iff
    rw [Bool.or_eq_true]
    exact inCube_fixAt_or hi a
  have hdisj : ∀ a : Assignment n,
      ¬ ((cov n U a && inCube (fixAt i ρ false) a) = true ∧
         (cov n U a && inCube (fixAt i ρ true) a) = true) := by
    intro a ⟨h1, h2⟩
    rw [Bool.and_eq_true] at h1 h2
    have hf : a i = false := ((inCube_fixAt_iff hi false a).mp h1.2).1
    have ht : a i = true := ((inCube_fixAt_iff hi true a).mp h2.2).1
    rw [hf] at ht
    exact Bool.noConfusion ht
  have hfun : (fun a : Assignment n => cov n U a && inCube ρ a)
      = fun a => (cov n U a && inCube (fixAt i ρ false) a)
          || (cov n U a && inCube (fixAt i ρ true) a) := by
    funext a
    rw [hor a, Bool.and_or_distrib_left]
  rw [covCount, covCount, covCount, hfun]
  exact satCount_or_disjoint _ _ hdisj

/-! ## El paso voraz -/

/-- Paso voraz en la coordenada `i`: si `ρ i` está libre y el invariante se cumple,
fija `i` al valor que minimiza `c` (probando primero `false`). -/
def gstep (n : Nat) (U : List (Pat n)) (i : Fin n) (ρ : Pat n) : Pat n :=
  if ρ i = none ∧ covCount n U ρ < 2 ^ freeCount n ρ then
    if covCount n U (fixAt i ρ false) < 2 ^ (freeCount n ρ - 1) then
      fixAt i ρ false
    else
      fixAt i ρ true
  else ρ

/-- El paso voraz preserva el invariante `c(ρ) < 2^{freeCount ρ}`. -/
theorem gstep_spec (n : Nat) (U : List (Pat n)) (i : Fin n) (ρ : Pat n)
    (h : covCount n U ρ < 2 ^ freeCount n ρ) :
    covCount n U (gstep n U i ρ) < 2 ^ freeCount n (gstep n U i ρ) := by
  by_cases hi : ρ i = none
  · have hcond : ρ i = none ∧ covCount n U ρ < 2 ^ freeCount n ρ := ⟨hi, h⟩
    have hsplit := covCount_split U hi
    have hf : freeCount n (fixAt i ρ false) = freeCount n ρ - 1 := freeCount_fixAt hi false
    have ht : freeCount n (fixAt i ρ true) = freeCount n ρ - 1 := freeCount_fixAt hi true
    have hpos : 1 ≤ freeCount n ρ := freeCount_pos hi
    have hpow : 2 ^ freeCount n ρ
        = 2 ^ (freeCount n ρ - 1) + 2 ^ (freeCount n ρ - 1) := by
      calc 2 ^ freeCount n ρ
          = 2 ^ (freeCount n ρ - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
        _ = 2 ^ (freeCount n ρ - 1) * 2 := Nat.pow_succ _ _
        _ = 2 ^ (freeCount n ρ - 1) + 2 ^ (freeCount n ρ - 1) := Nat.mul_two _
    show covCount n U (gstep n U i ρ) < 2 ^ freeCount n (gstep n U i ρ)
    rw [gstep, if_pos hcond]
    by_cases hc0 : covCount n U (fixAt i ρ false) < 2 ^ (freeCount n ρ - 1)
    · rw [if_pos hc0, hf]
      exact hc0
    · rw [if_neg hc0, ht]
      omega
  · have hnot : ¬ (ρ i = none ∧ covCount n U ρ < 2 ^ freeCount n ρ) :=
      fun hh => hi hh.1
    rw [gstep, if_neg hnot]
    exact h

/-- El paso voraz fija su coordenada (bajo el invariante). -/
theorem gstep_fixes (n : Nat) (U : List (Pat n)) (i : Fin n) (ρ : Pat n)
    (h : covCount n U ρ < 2 ^ freeCount n ρ) : gstep n U i ρ i ≠ none := by
  by_cases hi : ρ i = none
  · have hcond : ρ i = none ∧ covCount n U ρ < 2 ^ freeCount n ρ := ⟨hi, h⟩
    rw [gstep, if_pos hcond]
    split
    · simp [fixAt_self]
    · simp [fixAt_self]
  · rw [gstep, if_neg (fun hh => hi hh.1)]
    exact hi

/-- El paso voraz no toca las coordenadas ya fijadas. -/
theorem gstep_preserves (n : Nat) (U : List (Pat n)) {i : Fin n} {ρ : Pat n} {j : Fin n}
    (h : covCount n U ρ < 2 ^ freeCount n ρ) (hj : ρ j ≠ none) :
    gstep n U i ρ j ≠ none := by
  by_cases hji : j = i
  · subst hji
    exact gstep_fixes n U j ρ h
  · by_cases hi : ρ i = none
    · have hcond : ρ i = none ∧ covCount n U ρ < 2 ^ freeCount n ρ := ⟨hi, h⟩
      rw [gstep, if_pos hcond]
      split
      · rw [fixAt_ne hji]; exact hj
      · rw [fixAt_ne hji]; exact hj
    · rw [gstep, if_neg (fun hh => hi hh.1)]
      exact hj

/-! ## El procedimiento voraz completo -/

/-- Recorre la lista de coordenadas aplicando `gstep`. -/
def greedy (n : Nat) (U : List (Pat n)) : List (Fin n) → Pat n → Pat n
  | [], ρ => ρ
  | i :: rest, ρ => greedy n U rest (gstep n U i ρ)

/-- Patrón final del voraz: procesa todas las coordenadas en orden. -/
abbrev greedyFix (n : Nat) (U : List (Pat n)) : Pat n :=
  greedy n U (List.finRange n) (emptyPat n)

/-- Testigo: punto del cubo final. -/
abbrev witness (n : Nat) (U : List (Pat n)) : Assignment n :=
  fill (greedyFix n U)

theorem greedy_spec (n : Nat) (U : List (Pat n)) :
    ∀ (l : List (Fin n)) (ρ : Pat n), covCount n U ρ < 2 ^ freeCount n ρ →
      covCount n U (greedy n U l ρ) < 2 ^ freeCount n (greedy n U l ρ)
      ∧ (∀ j, ρ j ≠ none → (greedy n U l ρ) j ≠ none)
      ∧ (∀ i ∈ l, (greedy n U l ρ) i ≠ none)
      ∧ freeCount n (greedy n U l ρ) ≤ freeCount n ρ := by
  intro l
  induction l with
  | nil =>
      intro ρ h
      exact ⟨h, fun j hj => hj, (fun i hi => by cases hi), Nat.le_refl _⟩
  | cons i rest ih =>
      intro ρ h
      have hstep := gstep_spec n U i ρ h
      obtain ⟨h1, h2, h3, h4⟩ := ih (gstep n U i ρ) hstep
      refine ⟨h1, ?_, ?_, ?_⟩
      · intro j hj
        exact h2 j (gstep_preserves n U h hj)
      · intro j hj
        rw [List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact h2 j (by simpa using gstep_fixes n U j ρ h)
        · exact h3 j hj
      · have hle : freeCount n (gstep n U i ρ) ≤ freeCount n ρ := by
          by_cases hi : ρ i = none
          · have hcond : ρ i = none ∧ covCount n U ρ < 2 ^ freeCount n ρ := ⟨hi, h⟩
            rw [gstep, if_pos hcond]
            split
            · rw [freeCount_fixAt hi]; omega
            · rw [freeCount_fixAt hi]; omega
          · rw [gstep, if_neg (fun hh => hi hh.1)]
            exact Nat.le_refl _
        exact Nat.le_trans h4 hle

theorem freeCount_eq_zero : (n : Nat) → (ρ : Pat n) → (∀ i, ρ i ≠ none) → freeCount n ρ = 0
  | 0, _, _ => rfl
  | n + 1, ρ, h => by
      have h0 : ¬ (ρ 0 = none) := h 0
      have htail : freeCount n (fun i => ρ i.succ) = 0 :=
        freeCount_eq_zero n _ (fun i => h i.succ)
      show (if ρ 0 = none then 1 else 0) + freeCount n (fun i => ρ i.succ) = 0
      rw [if_neg h0, htail]

/-- `satCount = 0` fuerza que el predicado es falso en todas las asignaciones. -/
theorem satCount_eq_zero_iff {n : Nat} (q : Assignment n → Bool) :
    satCount n q = 0 ↔ ∀ a, q a ≠ true := by
  rw [satCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h a ha
    exact h a (mem_allAssignments n a) ha
  · intro h a _ ha
    exact h a ha

/-- `c(∅) = |Cov(U)|`. -/
theorem covCount_emptyPat (n : Nat) (U : List (Pat n)) :
    covCount n U (emptyPat n) = satCount n (cov n U) := by
  rw [covCount]
  congr 1
  funext a
  have h : inCube (emptyPat n) a = true := by
    rw [inCube_eq_true]
    intro i b hb
    exact absurd hb (by simp [emptyPat])
  rw [h]
  simp

theorem freeCount_greedyFix (n : Nat) (U : List (Pat n))
    (h : covCount n U (emptyPat n) < 2 ^ n) :
    freeCount n (greedyFix n U) = 0 := by
  have hbase : covCount n U (emptyPat n) < 2 ^ freeCount n (emptyPat n) := by
    rw [freeCount_emptyPat]
    exact h
  obtain ⟨_, _, hfix, _⟩ := greedy_spec n U (List.finRange n) (emptyPat n) hbase
  exact freeCount_eq_zero n _ (fun i => hfix i (List.mem_finRange i))

/-! ## Prop. 4.2: corrección del testigo -/

/-- **Prop. 4.2 (corrección)**: si `|Cov(U)| < 2^n`, el voraz produce un punto fuera de
`Cov(U)`. -/
theorem witness_not_cov (n : Nat) (U : List (Pat n))
    (h : covCount n U (emptyPat n) < 2 ^ n) :
    cov n U (witness n U) = false := by
  have hbase : covCount n U (emptyPat n) < 2 ^ freeCount n (emptyPat n) := by
    rw [freeCount_emptyPat]
    exact h
  obtain ⟨hspec, _, _, _⟩ := greedy_spec n U (List.finRange n) (emptyPat n) hbase
  have hf : freeCount n (greedyFix n U) = 0 := freeCount_greedyFix n U h
  have hzero : covCount n U (greedyFix n U) = 0 := by
    have hspec' : covCount n U (greedyFix n U) < 2 ^ freeCount n (greedyFix n U) := hspec
    rw [hf] at hspec'
    have h1 : covCount n U (greedyFix n U) < 1 := by simpa using hspec'
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h1)
  have hq := (satCount_eq_zero_iff
    (fun a : Assignment n => cov n U a && inCube (greedyFix n U) a)).mp hzero
  have hfill : inCube (greedyFix n U) (witness n U) = true := inCube_fill _
  cases hc : cov n U (witness n U) with
  | false => rfl
  | true =>
      exact absurd (by rw [hc, hfill]; rfl) (hq (witness n U))

/-- **Prop. 4.2** para familias disjuntas: `volSum n U < 2^n` da un testigo. -/
theorem witness_not_cov_disj {n : Nat} {U : List (Pat n)}
    (hU : disjFam n U) (h : volSum n U < 2 ^ n) :
    cov n U (witness n U) = false := by
  apply witness_not_cov
  rw [covCount_emptyPat, satCount_cov n U hU]
  exact h

/-- **Salida `SAT` de COVERTRACE (Alg. 3)**: si `#SAT(F) > 0`, el testigo voraz satisface
`F`. -/
theorem trace_witness_sat (n : Nat) (F : CNF n) (h : volSum n (trace n F) < 2 ^ n) :
    ∃ a : Assignment n, falsifies F a = false := by
  refine ⟨witness n (trace n F), ?_⟩
  have h1 := witness_not_cov_disj (disjFam_trace n F) h
  rw [cov_trace] at h1
  exact h1

/-- Criterio SAT del compilador: `F` es satisfacible sii el volumen de la familia
compilada es menor que `2^n`. -/
theorem satisfiable_iff_volSum_lt (n : Nat) (F : CNF n) :
    (∃ a : Assignment n, falsifies F a = false) ↔ volSum n (trace n F) < 2 ^ n := by
  constructor
  · rintro ⟨a, ha⟩
    have h1 := satCount_eq_sub_volSum n F
    have hsat : 0 < satCount n (fun b => !falsifies F b) := by
      apply List.length_pos_iff_exists_mem.mpr
      refine ⟨a, List.mem_filter.mpr ⟨mem_allAssignments n a, ?_⟩⟩
      rw [ha]; rfl
    omega
  · intro h
    obtain ⟨a, ha⟩ := trace_witness_sat n F h
    exact ⟨a, ha⟩

/-! ## Coste de un conteo: `c(ρ)` es una suma de `|U|` términos -/

/-- Para una familia disjunta, el conteo de una unión ponderada es la suma de los
conteos individuales. -/
theorem length_filter_cov_disjoint {n : Nat} (P : Assignment n → Bool) :
    (U : List (Pat n)) → disjFam n U →
      ((allAssignments n).filter (fun a => P a && cov n U a)).length
        = (U.map (fun u => ((allAssignments n).filter
            (fun a => P a && inCube u a)).length)).sum
  | [], _ => by
      have hnil : (List.filter (fun a : Assignment n => P a && cov n [] a)
          (allAssignments n)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a _ h
        exact absurd h (by simp [cov])
      rw [hnil]
      rfl
  | u :: t, hU => by
      have hnod := hU.1
      rw [List.nodup_cons] at hnod
      obtain ⟨hut, _⟩ := hnod
      have htail : disjFam n t := disjFam_cons_tail hU
      have hpair := pairDisj_of_disjFam hU
      have hfun : (fun a : Assignment n => P a && cov n (u :: t) a)
          = fun a => (P a && inCube u a) || (P a && cov n t a) := by
        funext a
        rw [cov_cons, Bool.and_or_distrib_left]
      have hdisj : ∀ a ∈ allAssignments n,
          ¬ ((P a && inCube u a) = true ∧ (P a && cov n t a) = true) := by
        intro a _ ⟨h1, h2⟩
        rw [Bool.and_eq_true] at h1 h2
        rw [cov_eq_true_iff] at h2
        obtain ⟨v, hv, hva⟩ := h2.2
        exact hpair u (by simp) v (List.mem_cons_of_mem _ hv)
          (fun huv => hut (huv ▸ hv)) a ⟨h1.2, hva⟩
      rw [hfun, length_filter_or _ _ _ hdisj, length_filter_cov_disjoint P t htail]
      rw [List.map_cons, List.sum_cons]

theorem map_congr {α β : Type} {f g : α → β} : (l : List α) → (∀ x, f x = g x) →
    l.map f = l.map g
  | [], _ => rfl
  | x :: t, h => by
      rw [List.map_cons, List.map_cons, h x, map_congr t h]

/-- **Coste `O(|U|)` de un conteo**: para una familia disjunta, `c(ρ)` es la suma de
`|U|` términos. -/
theorem covCount_sum {n : Nat} {U : List (Pat n)} (hU : disjFam n U) (ρ : Pat n) :
    covCount n U ρ
      = (U.map (fun u => satCount n (fun a => inCube u a && inCube ρ a))).sum := by
  have hfun : (fun a : Assignment n => cov n U a && inCube ρ a)
      = fun a => inCube ρ a && cov n U a := by
    funext a
    exact Bool.and_comm _ _
  show ((allAssignments n).filter (fun a => cov n U a && inCube ρ a)).length = _
  rw [hfun]
  have h := length_filter_cov_disjoint (fun a => inCube ρ a) U hU
  rw [h]
  have hcount : ∀ u : Pat n,
      ((allAssignments n).filter (fun a => inCube ρ a && inCube u a)).length
        = satCount n (fun a => inCube u a && inCube ρ a) := by
    intro u
    show ((allAssignments n).filter (fun a => inCube ρ a && inCube u a)).length
      = ((allAssignments n).filter (fun a => inCube u a && inCube ρ a)).length
    congr 1
    apply List.filter_congr
    intro a _
    exact Bool.and_comm _ _
  rw [map_congr _ hcount]

/-! ## Coste del testigo (Prop. 4.2) -/

/-- Coste del voraz en «términos evaluados»: en cada coordenada procesada se evalúa un
conteo, que es una suma de `|U|` términos. -/
def witnessWork (n : Nat) (U : List (Pat n)) : Pat n → List (Fin n) → Nat
  | _, [] => 0
  | ρ, i :: rest => U.length + witnessWork n U (gstep n U i ρ) rest

theorem witnessWork_eq (n : Nat) (U : List (Pat n)) :
    ∀ (l : List (Fin n)) (ρ : Pat n), witnessWork n U ρ l = l.length * U.length
  | [], ρ => by simp [witnessWork]
  | i :: rest, ρ => by
      show U.length + witnessWork n U (gstep n U i ρ) rest
        = (rest.length + 1) * U.length
      rw [witnessWork_eq n U rest (gstep n U i ρ)]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Prop. 4.2 (coste)**: el voraz hace exactamente `n·|U|` evaluaciones de término
(`n` niveles, `|U|` términos por conteo). -/
theorem witnessWork_le (n : Nat) (U : List (Pat n)) :
    witnessWork n U (emptyPat n) (List.finRange n) = n * U.length := by
  rw [witnessWork_eq, List.length_finRange]

/-! ## Contabilidad de la fragmentación (Def. 5.1, Prop. 5.2) -/

/-- Total de piezas producidas por todas las llamadas a `CubeDiff` al procesar `F` desde
la familia `U`, con multiplicidad (`T` de la Def. 5.1). -/
def workT (n : Nat) : (U : List (Pat n)) → (F : CNF n) → Nat
  | _, [] => 0
  | U, C :: T => (pieces n U (clausePattern C)).length + workT n (stepFam n U C) T

/-- **Contabilidad**: la familia final tiene `|U_0| + T` cubos. -/
theorem foldl_stepFam_length (n : Nat) (F : CNF n) :
    ∀ U : List (Pat n), (F.foldl (stepFam n) U).length = U.length + workT n U F := by
  induction F with
  | nil => intro U; rfl
  | cons C T ih =>
      intro U
      show (T.foldl (stepFam n) (stepFam n U C)).length
        = U.length + ((pieces n U (clausePattern C)).length + workT n (stepFam n U C) T)
      rw [ih (stepFam n U C)]
      have hadd : (stepFam n U C).length = U.length + (pieces n U (clausePattern C)).length := by
        show (addCube n U (clausePattern C)).length = _
        rw [addCube, List.length_append]
      rw [hadd]
      omega

/-- `S ≤ T`: como `AddCube` solo añade cubos, el tamaño máximo de la familia es el final,
y el final es exactamente `T`. -/
theorem trace_length_eq_workT (n : Nat) (F : CNF n) :
    (trace n F).length = workT n [] F := by
  have h := foldl_stepFam_length n F []
  rw [List.length_nil, Nat.zero_add] at h
  exact h

theorem foldl_stepFam_length_mono (n : Nat) (F : CNF n) (U : List (Pat n)) :
    U.length ≤ (F.foldl (stepFam n) U).length := by
  rw [foldl_stepFam_length]
  exact Nat.le_add_right _ _

/-! ### La necesidad del término `+m`: cláusulas idénticas -/

theorem cubeSubset_self (n : Nat) (q : Pat n) : cubeSubset q q = true := by
  rw [cubeSubset_eq_true]
  intro a ha
  exact ha

theorem compatible_self (n : Nat) (q : Pat n) : compatible q q = true := by
  rw [compatible_iff_exists]
  exact ⟨fill q, inCube_fill q, inCube_fill q⟩

theorem cubeDiff_self (n : Nat) (q : Pat n) : cubeDiff n q q = [] := by
  have hc : compatible q q = true := compatible_self n q
  have hnot : ¬ (!compatible q q) = true := by rw [hc]; simp
  exact cubeDiff_of_subset hnot (cubeSubset_self n q)

theorem pieces_nil (n : Nat) (q : Pat n) : pieces n [] q = [q] := rfl

theorem pieces_self (n : Nat) (q : Pat n) : pieces n [q] q = [] := by
  show ([q] : List (Pat n)).foldl (fun acc R => subFamily n R acc) [q] = []
  show subFamily n q [q] = []
  show ([q] : List (Pat n)).flatMap (fun p => cubeDiff n p q) = []
  rw [List.flatMap_cons, cubeDiff_self, List.flatMap_nil, List.append_nil]

theorem stepFam_nil (n : Nat) (C : Clause n) :
    stepFam n [] C = [clausePattern C] := by
  show addCube n [] (clausePattern C) = _
  rw [addCube, pieces_nil, List.nil_append]

theorem stepFam_self (n : Nat) (C : Clause n) :
    stepFam n [clausePattern C] C = [clausePattern C] := by
  show addCube n [clausePattern C] (clausePattern C) = _
  rw [addCube, pieces_self, List.append_nil]

/-- Con `m ≥ 1` cláusulas idénticas, `T = 1`: la familia final es un solo cubo. -/
theorem workT_replicate (n : Nat) (C : Clause n) (m : Nat) :
    workT n [] (List.replicate (m + 1) C) = 1 := by
  have hgen : ∀ k : Nat, workT n [clausePattern C] (List.replicate k C) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
        show (pieces n [clausePattern C] (clausePattern C)).length
          + workT n (stepFam n [clausePattern C] C) (List.replicate j C) = 0
        rw [pieces_self, stepFam_self]
        simp only [List.length_nil, Nat.zero_add]
        exact ih
  show (pieces n [] (clausePattern C)).length
    + workT n (stepFam n [] C) (List.replicate m C) = 1
  rw [pieces_nil, stepFam_nil]
  simp [hgen m]

/-- Además, `T = 1` pero el número de pasos (llamadas a `AddCube`) es `m + 1`: el término
`+m` de la Prop. 5.2 es necesario. -/
theorem trace_replicate_singleton (n : Nat) (C : Clause n) (m : Nat) :
    trace n (List.replicate (m + 1) C) = [clausePattern C] := by
  have hgen : ∀ k : Nat,
      (List.replicate k C).foldl (stepFam n) [clausePattern C] = [clausePattern C] := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
        show (List.replicate j C).foldl (stepFam n) (stepFam n [clausePattern C] C)
          = [clausePattern C]
        rw [stepFam_self]
        exact ih
  show (List.replicate (m + 1) C).foldl (stepFam n) [] = [clausePattern C]
  rw [List.replicate_succ]
  show (List.replicate m C).foldl (stepFam n) (stepFam n [] C) = [clausePattern C]
  rw [stepFam_nil]
  exact hgen m

end Riveros.SAT
