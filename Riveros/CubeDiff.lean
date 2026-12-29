import Riveros.CubeVolume

/-!
# P3.1 — `CubeDiff`: descomposición disjunta de una diferencia de cubos

Fuente: O. Riveros, *COVERTRACE-SAT: compilación por subcubos disjuntos*, Parte I,
§3.2 (Alg. 1, Lema 3.2) y §3.3 (Alg. 2, Teo. 4.1).

Dado un cubo `Q(p)` y un cubo `Q(r)`, `cubeDiff p r` descompone `Q(p) \ Q(r)` en
subcubos disjuntos, fijando coordenadas libres de `p` que `r` fija.

La descomposición es explícita: para cada coordenada `i` fijada por `r` y libre en `p`,
se emite el cubo que fija las coordenadas candidatas `< i` al valor de `r`, fija `i`
al valor complementario, y en el resto copia `p`. La familia se indexa por el conjunto
`supp(r) \ supp(p)`, que es la cota del Lema 3.2.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Fijar una coordenada de un patrón -/

/-- Fija la coordenada `i` del patrón al valor `b`. -/
def fixAt {n : Nat} (i : Fin n) (p : Fin n → Option Bool) (b : Bool) : Fin n → Option Bool :=
  fun j => if j = i then some b else p j

theorem fixAt_self {n : Nat} (i : Fin n) (p : Fin n → Option Bool) (b : Bool) :
    fixAt i p b i = some b := by
  simp [fixAt]

theorem fixAt_ne {n : Nat} {i j : Fin n} (hij : j ≠ i) (p : Fin n → Option Bool) (b : Bool) :
    fixAt i p b j = p j := by
  simp [fixAt, hij]

/-- Un cubo fijado en una coordenada libre de `p` es un subcubo de `Q(p)`. -/
theorem inCube_fixAt_iff {n : Nat} {i : Fin n} {p : Fin n → Option Bool} (hi : p i = none)
    (b : Bool) (a : Assignment n) :
    inCube (fixAt i p b) a = true ↔ a i = b ∧ inCube p a = true := by
  rw [inCube_eq_true, inCube_eq_true]
  constructor
  · intro h
    refine ⟨h i b (fixAt_self i p b), ?_⟩
    intro j c hc
    by_cases hj : j = i
    · subst hj
      rw [hi] at hc
      cases hc
    · have hc' : fixAt i p b j = some c := by
        rw [fixAt_ne hj p b]
        exact hc
      exact h j c hc'
  · rintro ⟨hb, hp⟩ j c hjc
    by_cases hj : j = i
    · subst hj
      rw [fixAt_self] at hjc
      have hc' : b = c := Option.some.inj hjc
      rw [← hc']
      exact hb
    · have hfix := fixAt_ne hj p b
      rw [hfix] at hjc
      exact hp j c hjc

/-! ## Compatibilidad e inclusión de cubos -/

/-- `Q(p) ∩ Q(r) ≠ ∅`: los patrones no se contradicen en ninguna coordenada fijada
por ambos. -/
def compatible {n : Nat} (p r : Fin n → Option Bool) : Bool :=
  allFin n (fun i => match p i, r i with
    | some a, some b => a == b
    | _, _ => true)

/-- `Q(p) ⊆ Q(r)`: toda coordenada fijada por `r` lo está por `p` con el mismo valor. -/
def cubeSubset {n : Nat} (p r : Fin n → Option Bool) : Bool :=
  allFin n (fun i => match r i with
    | none => true
    | some b => p i == some b)

theorem compatible_eq_true {n : Nat} (p r : Fin n → Option Bool) :
    compatible p r = true ↔
      ∀ i : Fin n, ∀ a b : Bool, p i = some a → r i = some b → a = b := by
  rw [compatible, allFin_eq_true]
  constructor
  · intro h i a b ha hb
    have hi := h i
    simp [ha, hb] at hi
    exact hi
  · intro h i
    cases hp : p i with
    | none => rfl
    | some a =>
        cases hr : r i with
        | none => rfl
        | some b => simp [h i a b hp hr]

theorem compatible_of_no_conflict {n : Nat} {p r : Fin n → Option Bool}
    (h : ¬ ∃ i : Fin n, ∃ a b : Bool, p i = some a ∧ r i = some b ∧ a ≠ b) :
    compatible p r = true := by
  rw [compatible_eq_true]
  intro i a b ha hb
  by_cases hne : a = b
  · exact hne
  · exact absurd ⟨i, a, b, ha, hb, hne⟩ h

theorem compatible_false {n : Nat} {p r : Fin n → Option Bool} (h : compatible p r = false) :
    ∃ i : Fin n, ∃ a b : Bool, p i = some a ∧ r i = some b ∧ a ≠ b := by
  by_cases hno : ∃ i : Fin n, ∃ a b : Bool, p i = some a ∧ r i = some b ∧ a ≠ b
  · exact hno
  · have ht := compatible_of_no_conflict hno
    rw [h] at ht
    exact Bool.noConfusion ht

/-- Un punto común existe sii los patrones son compatibles. -/
theorem compatible_iff_exists {n : Nat} (p r : Fin n → Option Bool) :
    compatible p r = true ↔ ∃ a : Assignment n, inCube p a = true ∧ inCube r a = true := by
  constructor
  · intro h
    refine ⟨fun i => match p i with
      | some b => b
      | none => match r i with
        | some c => c
        | none => false, ?_, ?_⟩
    · rw [inCube_eq_true]
      intro i b hb
      simp [hb]
    · rw [inCube_eq_true]
      intro i b hb
      rw [compatible_eq_true] at h
      cases hp : p i with
      | none => simp [hp, hb]
      | some c =>
          have hcb : c = b := h i c b hp hb
          simp [hcb]
  · rintro ⟨a, hp, hr⟩
    rw [compatible_eq_true]
    intro i x y hx hy
    rw [inCube_eq_true] at hp hr
    have hx' : a i = x := hp i x hx
    have hy' : a i = y := hr i y hy
    rw [← hx', hy']

theorem cubeSubset_eq_true {n : Nat} (p r : Fin n → Option Bool) :
    cubeSubset p r = true ↔ ∀ a : Assignment n, inCube p a = true → inCube r a = true := by
  rw [cubeSubset, allFin_eq_true]
  constructor
  · intro h a hp
    rw [inCube_eq_true] at hp ⊢
    intro i b hb
    have hi := h i
    rw [hb] at hi
    simp only [beq_iff_eq] at hi
    exact hp i b hi
  · intro h i
    cases hr : r i with
    | none => rfl
    | some b =>
        by_cases hb : p i = some b
        · simp [hb]
        · exfalso
          cases hp : p i with
          | none =>
              let a : Assignment n := fun j => if j = i then !b else fill p j
              have hpa : inCube p a = true := by
                rw [inCube_eq_true]
                intro j c hc
                by_cases hj : j = i
                · subst hj
                  rw [hp] at hc
                  cases hc
                · have hfill := (inCube_eq_true p (fill p)).mp (inCube_fill p) j c hc
                  simp [a, hj, hfill]
              have hra := h a hpa
              rw [inCube_eq_true] at hra
              have := hra i b hr
              simp [a] at this
          | some b' =>
              have hra := h (fill p) (inCube_fill p)
              rw [inCube_eq_true] at hra
              have := hra i b hr
              simp [fill, hp] at this
              exact hb (by rw [hp, this])

/-- `cubeSubset` es correcto en la dirección que se usa: subconjunto de soportes. -/
theorem cubeSubset_spec {n : Nat} {p r : Fin n → Option Bool} (h : cubeSubset p r = true) :
    ∀ a : Assignment n, inCube p a = true → inCube r a = true :=
  (cubeSubset_eq_true p r).mp h

/-! ## El índice candidato: primera coordenada fijada por `r` y libre en `p` -/

/-- ¿Es `i` una coordenada fijada en `r` y libre en `p`? -/
def isCand {n : Nat} (p r : Fin n → Option Bool) (i : Fin n) : Bool :=
  decide (p i = none) && decide (r i ≠ none)

/-- Busca la primera coordenada fijada en `r` y libre en `p`. -/
def findFree : (n : Nat) → (Fin n → Option Bool) → (Fin n → Option Bool) → Option (Fin n)
  | 0, _, _ => none
  | n + 1, p, r =>
      if isCand p r 0 then some 0
      else (findFree n (fun i => p i.succ) (fun i => r i.succ)).map Fin.succ

theorem isCand_iff {n : Nat} (p r : Fin n → Option Bool) (i : Fin n) :
    isCand p r i = true ↔ p i = none ∧ r i ≠ none := by
  simp [isCand]

/-- Si `findFree` devuelve `some i`, entonces `i` está libre en `p` y fijada en `r`. -/
theorem findFree_spec : (n : Nat) → (p r : Fin n → Option Bool) → (i : Fin n) →
    findFree n p r = some i → p i = none ∧ r i ≠ none
  | 0, _, _, i, _ => i.elim0
  | n + 1, p, r, i, h => by
      unfold findFree at h
      split at h
      · rename_i hc
        have hc' := (isCand_iff p r 0).mp hc
        have hi : (0 : Fin (n + 1)) = i := by
          have : some (0 : Fin (n + 1)) = some i := h
          exact Option.some.inj this
        subst hi
        exact hc'
      · rename_i hc
        cases hf : findFree n (fun i => p i.succ) (fun i => r i.succ) with
        | none => rw [hf] at h; simp at h
        | some j =>
            rw [hf] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact findFree_spec n (fun i => p i.succ) (fun i => r i.succ) j hf

/-- Recíproco: si hay candidato, `findFree` encuentra uno. -/
theorem findFree_exists : (n : Nat) → (p r : Fin n → Option Bool) →
    (∃ i : Fin n, p i = none ∧ r i ≠ none) → ∃ i : Fin n, findFree n p r = some i
  | 0, _, _, h => by
      obtain ⟨i, _⟩ := h
      exact i.elim0
  | n + 1, p, r, h => by
      unfold findFree
      by_cases hc : isCand p r 0 = true
      · refine ⟨0, ?_⟩
        rw [if_pos hc]
      · rw [if_neg hc]
        obtain ⟨i, hi⟩ := h
        cases i using Fin.cases with
        | zero => exact absurd ((isCand_iff p r 0).mpr hi) hc
        | succ j =>
            have htail : ∃ k : Fin n, (fun i => p i.succ) k = none ∧
                (fun i => r i.succ) k ≠ none := ⟨j, hi.1, hi.2⟩
            obtain ⟨k, hk⟩ := findFree_exists n (fun i => p i.succ) (fun i => r i.succ) htail
            refine ⟨k.succ, ?_⟩
            rw [hk]
            rfl

/-- Si `findFree` no encuentra candidato, no hay ninguno. -/
theorem findFree_none : (n : Nat) → (p r : Fin n → Option Bool) →
    findFree n p r = none → ∀ i : Fin n, ¬ (p i = none ∧ r i ≠ none)
  | 0, _, _, _, i => i.elim0
  | n + 1, p, r, h, i => by
      unfold findFree at h
      split at h
      · rename_i hc
        cases h
      · rename_i hc
        have hc' : ¬ (p 0 = none ∧ r 0 ≠ none) := fun hh => hc ((isCand_iff p r 0).mpr hh)
        cases i using Fin.cases with
        | zero => exact hc'
        | succ j =>
            cases hf : findFree n (fun i => p i.succ) (fun i => r i.succ) with
            | none =>
                have hih := findFree_none n (fun i => p i.succ) (fun i => r i.succ) hf
                exact hih j
            | some k =>
                rw [hf] at h
                simp at h

/-! ## Medida de terminación: número de candidatos -/

/-- Número de coordenadas fijadas en `r` y libres en `p` (tamaño de `supp(r) \ supp(p)`). -/
def diffCount : (n : Nat) → (Fin n → Option Bool) → (Fin n → Option Bool) → Nat
  | 0, _, _ => 0
  | n + 1, p, r =>
      (if p 0 = none ∧ r 0 ≠ none then 1 else 0)
        + diffCount n (fun i => p i.succ) (fun i => r i.succ)

/-- Si hay un candidato, la medida es positiva. -/
theorem diffCount_pos : (n : Nat) → (p r : Fin n → Option Bool) → (i : Fin n) →
    p i = none → r i ≠ none → 1 ≤ diffCount n p r
  | 0, _, _, i, _, _ => i.elim0
  | n + 1, p, r, i, hp, hr => by
      cases i using Fin.cases with
      | zero =>
          have h1 : (if p 0 = none ∧ r 0 ≠ none then 1 else 0) = 1 := by
            simp [hp, hr]
          show 1 ≤ (if p 0 = none ∧ r 0 ≠ none then 1 else 0)
            + diffCount n (fun i => p i.succ) (fun i => r i.succ)
          omega
      | succ j =>
          have ih := diffCount_pos n (fun i => p i.succ) (fun i => r i.succ) j hp hr
          show 1 ≤ (if p 0 = none ∧ r 0 ≠ none then 1 else 0)
            + diffCount n (fun i => p i.succ) (fun i => r i.succ)
          omega

/-- Fijar un candidato reduce la medida exactamente en 1. -/
theorem diffCount_fixAt : (n : Nat) → (p r : Fin n → Option Bool) → (i : Fin n) →
    p i = none → r i ≠ none →
    diffCount n (fixAt i p ((r i).getD false)) r + 1 = diffCount n p r
  | 0, _, _, i, _, _ => i.elim0
  | n + 1, p, r, i, hp, hr => by
      cases i using Fin.cases with
      | zero =>
          have hfix0 : fixAt (0 : Fin (n + 1)) p ((r 0).getD false) 0
              = some ((r 0).getD false) := fixAt_self _ _ _
          have htail : (fun j : Fin n => fixAt (0 : Fin (n + 1)) p ((r 0).getD false) j.succ)
              = (fun j => p j.succ) := by
            funext j
            exact fixAt_ne (i := 0) (j := j.succ) (fun h => Fin.succ_ne_zero j h) p _
          have h1 : (if p 0 = none ∧ r 0 ≠ none then 1 else 0) = 1 := by simp [hp, hr]
          have h2 : (if fixAt (0 : Fin (n + 1)) p ((r 0).getD false) 0 = none ∧ r 0 ≠ none
              then 1 else 0) = 0 := by
            simp [hfix0]
          show diffCount (n + 1) (fixAt 0 p ((r 0).getD false)) r + 1
              = diffCount (n + 1) p r
          show ((if fixAt (0 : Fin (n + 1)) p ((r 0).getD false) 0 = none ∧ r 0 ≠ none
              then 1 else 0)
            + diffCount n (fun j => fixAt 0 p ((r 0).getD false) j.succ)
                (fun j => r j.succ)) + 1
            = (if p 0 = none ∧ r 0 ≠ none then 1 else 0)
              + diffCount n (fun j => p j.succ) (fun j => r j.succ)
          rw [htail, h1, h2]
          omega
      | succ k =>
          have hp' : (fun j : Fin n => p j.succ) k = none := hp
          have hr' : (fun j : Fin n => r j.succ) k ≠ none := hr
          have ih := diffCount_fixAt n (fun j => p j.succ) (fun j => r j.succ) k hp' hr'
          have hhead : fixAt (k.succ : Fin (n + 1)) p ((r k.succ).getD false) 0 = p 0 :=
            fixAt_ne (i := k.succ) (j := 0) (fun h => Fin.succ_ne_zero k h.symm) p _
          have htail : (fun j : Fin n =>
                fixAt (k.succ : Fin (n + 1)) p ((r k.succ).getD false) j.succ)
              = fixAt k (fun j => p j.succ) ((r k.succ).getD false) := by
            funext j
            simp only [fixAt, Fin.succ_inj]
          show diffCount (n + 1) (fixAt k.succ p ((r (k.succ)).getD false)) r + 1
              = diffCount (n + 1) p r
          show ((if fixAt (k.succ : Fin (n + 1)) p ((r k.succ).getD false) 0 = none
                ∧ r 0 ≠ none then 1 else 0)
            + diffCount n (fun j => fixAt (k.succ : Fin (n + 1)) p ((r k.succ).getD false) j.succ)
                (fun j => r j.succ)) + 1
            = (if p 0 = none ∧ r 0 ≠ none then 1 else 0)
              + diffCount n (fun j => p j.succ) (fun j => r j.succ)
          rw [hhead, htail]
          omega

/-! ## El algoritmo `CubeDiff` -/

/-- Valor de `r` en la coordenada `i` (con `false` por defecto). -/
def rBit {n : Nat} (r : Fin n → Option Bool) (i : Fin n) : Bool := (r i).getD false

theorem rBit_spec {n : Nat} {r : Fin n → Option Bool} {i : Fin n} (h : r i ≠ none) :
    r i = some (rBit r i) := by
  cases hr : r i with
  | none => exact absurd hr h
  | some c => simp [rBit, hr]

/-- **Alg. 1 `CubeDiff`**: descomposición disjunta de `Q(p) \ Q(r)`.

Si `Q(p) ∩ Q(r) = ∅` devuelve `[p]`; si `Q(p) ⊆ Q(r)` devuelve la familia vacía; en otro
caso toma la primera coordenada `i` fijada en `r` y libre en `p`, emite el cubo
`fixAt i p (!b)` (con `b = r_i`) y continúa con `p_i := b`. -/
def cubeDiff (n : Nat) (p r : Fin n → Option Bool) : List (Fin n → Option Bool) :=
  if !compatible p r then [p]
  else if cubeSubset p r then []
  else
    match hfree : findFree n p r with
    | none => []
    | some i => fixAt i p (!rBit r i) :: cubeDiff n (fixAt i p (rBit r i)) r
termination_by diffCount n p r
decreasing_by
  have hspec := findFree_spec n p r i hfree
  obtain ⟨hp, hr⟩ := hspec
  have hfix : diffCount n (fixAt i p (rBit r i)) r + 1 = diffCount n p r :=
    diffCount_fixAt n p r i hp hr
  omega

/-! ## Ecuaciones de las ramas -/

theorem cubeDiff_of_not_compatible {n : Nat} {p r : Fin n → Option Bool}
    (h : (!compatible p r) = true) : cubeDiff n p r = [p] := by
  rw [cubeDiff.eq_def]
  simp [h]

theorem cubeDiff_of_subset {n : Nat} {p r : Fin n → Option Bool}
    (hn : ¬ (!compatible p r) = true) (hs : cubeSubset p r = true) :
    cubeDiff n p r = [] := by
  rw [cubeDiff.eq_def]
  simp [hn, hs]

theorem cubeDiff_of_none {n : Nat} {p r : Fin n → Option Bool}
    (hn : ¬ (!compatible p r) = true) (hs : ¬ cubeSubset p r = true)
    (hf : findFree n p r = none) : cubeDiff n p r = [] := by
  rw [cubeDiff.eq_def, if_neg hn, if_neg hs]
  split
  · rfl
  · rename_i i heq
    rw [hf] at heq
    exact absurd heq (by simp)

theorem cubeDiff_of_some {n : Nat} {p r : Fin n → Option Bool} {i : Fin n}
    (hn : ¬ (!compatible p r) = true) (hs : ¬ cubeSubset p r = true)
    (hf : findFree n p r = some i) :
    cubeDiff n p r = fixAt i p (!rBit r i) :: cubeDiff n (fixAt i p (rBit r i)) r := by
  rw [cubeDiff.eq_def, if_neg hn, if_neg hs]
  split
  · rename_i heq
    rw [hf] at heq
    exact absurd heq (by simp)
  · rename_i i' heq
    rw [hf] at heq
    have hi' : i = i' := Option.some.inj heq
    subst hi'
    rfl

/-! ## Correctitud estructural: subcubo de `Q(p)` y fuera de `Q(r)` -/

/-- Fijar un candidato preserva la compatibilidad. -/
theorem compatible_fixAt {n : Nat} {p r : Fin n → Option Bool} {i : Fin n}
    (hc : compatible p r = true) (hp : p i = none) (hr : r i ≠ none) :
    compatible (fixAt i p (rBit r i)) r = true := by
  rw [compatible_iff_exists] at hc ⊢
  obtain ⟨a, hpa, hra⟩ := hc
  have hri : r i = some (rBit r i) := rBit_spec hr
  have hai : a i = rBit r i := (inCube_eq_true r a).mp hra i (rBit r i) hri
  exact ⟨a, (inCube_fixAt_iff hp (rBit r i) a).mpr ⟨hai, hpa⟩, hra⟩

/-- Todo cubo emitido por `CubeDiff` es un subcubo de `Q(p)`. -/
theorem cubeDiff_subset_p (n : Nat) (r : Fin n → Option Bool) :
    ∀ p : Fin n → Option Bool, ∀ d ∈ cubeDiff n p r, ∀ a : Assignment n,
      inCube d a = true → inCube p a = true := by
  apply cubeDiff.induct n r (fun p => ∀ d ∈ cubeDiff n p r, ∀ a : Assignment n,
    inCube d a = true → inCube p a = true)
  · intro x hc d hd a ha
    rw [cubeDiff_of_not_compatible hc] at hd
    rw [List.mem_singleton] at hd
    subst hd
    exact ha
  · intro x hnc hs d hd
    rw [cubeDiff_of_subset hnc hs] at hd
    cases hd
  · intro x hnc hns hf d hd
    rw [cubeDiff_of_none hnc hns hf] at hd
    cases hd
  · intro x hnc hns i hf ih d hd a ha
    obtain ⟨hp, _⟩ := findFree_spec n x r i hf
    rw [cubeDiff_of_some hnc hns hf] at hd
    rw [List.mem_cons] at hd
    rcases hd with h | h
    · subst h
      exact ((inCube_fixAt_iff hp (!rBit r i) a).mp ha).2
    · have hfix := ih d h a ha
      exact ((inCube_fixAt_iff hp (rBit r i) a).mp hfix).2

/-- Todo cubo emitido está fuera de `Q(r)`, **sin hipótesis**: ningún punto de un cubo
de `cubeDiff p r` está en `Q(r)`. Si `Q(p) ∩ Q(r) = ∅`, la familia es `[p]` y la
conclusión es la definición de incompatibilidad (`compatible_iff_exists`). -/
theorem cubeDiff_not_in_r (n : Nat) (r : Fin n → Option Bool) :
    ∀ p : Fin n → Option Bool, ∀ d ∈ cubeDiff n p r, ∀ a : Assignment n,
      inCube d a = true → inCube r a = false := by
  apply cubeDiff.induct n r (fun p => ∀ d ∈ cubeDiff n p r, ∀ a : Assignment n,
    inCube d a = true → inCube r a = false)
  · intro x hc d hd a ha
    have hcf : compatible x r = false := by
      cases h : compatible x r with
      | true => rw [h] at hc; simp at hc
      | false => rfl
    rw [cubeDiff_of_not_compatible hc] at hd
    rw [List.mem_singleton] at hd
    rw [hd] at ha
    cases hr : inCube r a with
    | false => rfl
    | true =>
        exfalso
        have hcontra : compatible x r = true := (compatible_iff_exists x r).mpr ⟨a, ha, hr⟩
        rw [hcf] at hcontra
        exact Bool.noConfusion hcontra
  · intro x hnc hs d hd
    rw [cubeDiff_of_subset hnc hs] at hd
    cases hd
  · intro x hnc hns hf d hd
    rw [cubeDiff_of_none hnc hns hf] at hd
    cases hd
  · intro x hnc hns i hf ih d hd a ha
    obtain ⟨hpi, hri⟩ := findFree_spec n x r i hf
    have hr : r i = some (rBit r i) := rBit_spec hri
    rw [cubeDiff_of_some hnc hns hf] at hd
    rw [List.mem_cons] at hd
    rcases hd with h | h
    · subst h
      have hai : a i = !rBit r i := ((inCube_fixAt_iff hpi (!rBit r i) a).mp ha).1
      cases hrin : inCube r a with
      | false => rfl
      | true =>
          exfalso
          rw [inCube_eq_true] at hrin
          have h2 := hrin i (rBit r i) hr
          rw [hai] at h2
          cases b : rBit r i <;> simp [b] at h2
    · exact ih d h a ha

/-- Las coordenadas fijadas por `p` se conservan en todo cubo emitido: los cubos de
`CubeDiff` son refuerzos de `p`. -/
theorem cubeDiff_fixes (n : Nat) (r : Fin n → Option Bool) :
    ∀ p : Fin n → Option Bool, ∀ d ∈ cubeDiff n p r, ∀ i : Fin n, ∀ c : Bool,
      p i = some c → d i = some c := by
  apply cubeDiff.induct n r (fun p => ∀ d ∈ cubeDiff n p r, ∀ i : Fin n, ∀ c : Bool,
    p i = some c → d i = some c)
  · intro x hc d hd i c hci
    rw [cubeDiff_of_not_compatible hc] at hd
    rw [List.mem_singleton] at hd
    subst hd
    exact hci
  · intro x hnc hs d hd
    rw [cubeDiff_of_subset hnc hs] at hd
    cases hd
  · intro x hnc hns hf d hd
    rw [cubeDiff_of_none hnc hns hf] at hd
    cases hd
  · intro x hnc hns i hf ih d hd j c hjc
    obtain ⟨hpi, hri⟩ := findFree_spec n x r i hf
    rw [cubeDiff_of_some hnc hns hf] at hd
    rw [List.mem_cons] at hd
    rcases hd with h | h
    · subst h
      by_cases hji : j = i
      · subst hji
        rw [hpi] at hjc
        cases hjc
      · rw [fixAt_ne hji x (!rBit r i)]
        exact hjc
    · apply ih d h j c
      by_cases hji : j = i
      · subst hji
        rw [hpi] at hjc
        cases hjc
      · rw [fixAt_ne hji x (rBit r i)]
        exact hjc

/-! ## Cobertura exacta de la diferencia -/

/-- **Corrección de Alg. 1** (Teo. 4.1): si `Q(p) ∩ Q(r) ≠ ∅`, la familia
`cubeDiff p r` cubre exactamente `Q(p) \ Q(r)`. -/
theorem cubeDiff_covers (n : Nat) (r : Fin n → Option Bool) :
    ∀ p : Fin n → Option Bool, compatible p r = true →
      covers (cubeDiff n p r) (fun a => inCube p a && !inCube r a) := by
  apply cubeDiff.induct n r (fun p => compatible p r = true →
    covers (cubeDiff n p r) (fun a => inCube p a && !inCube r a))
  · intro x hc hcomp
    have hcf : compatible x r = false := by
      cases h : compatible x r with
      | true => rw [h] at hc; simp at hc
      | false => rfl
    rw [hcf] at hcomp
    exact Bool.noConfusion hcomp
  · intro x hnc hs hcomp a
    rw [cubeDiff_of_subset hnc hs]
    constructor
    · intro h
      rw [Bool.and_eq_true] at h
      obtain ⟨hpa, hrb⟩ := h
      have hra := cubeSubset_spec hs a hpa
      rw [hra] at hrb
      exact Bool.noConfusion hrb
    · rintro ⟨d, hd, _⟩
      cases hd
  · intro x hnc hns hf hcomp a
    rw [cubeDiff_of_none hnc hns hf]
    constructor
    · intro h
      rw [Bool.and_eq_true] at h
      obtain ⟨hpa, hrb⟩ := h
      have hra : inCube r a = false := by
        cases hri : inCube r a with
        | false => rfl
        | true => rw [hri] at hrb; exact Bool.noConfusion hrb
      -- existe una coordenada donde `a` no cumple `r`
      have hex : ∃ j : Fin n, ∃ b : Bool, r j = some b ∧ a j ≠ b := by
        apply Classical.byContradiction
        intro hno
        have hall : ∀ j : Fin n, ∀ b : Bool, r j = some b → a j = b := by
          intro j b hj
          by_cases hab : a j = b
          · exact hab
          · exact absurd ⟨j, b, hj, hab⟩ hno
        have : inCube r a = true := (inCube_eq_true r a).mpr hall
        rw [hra] at this
        exact Bool.noConfusion this
      obtain ⟨j, b, hbj, hne⟩ := hex
      have hxj : x j = none := by
        cases hx : x j with
        | none => rfl
        | some c =>
            exfalso
            have hcb : c = b := (compatible_eq_true x r).mp hcomp j c b hx hbj
            have hac : a j = c := (inCube_eq_true x a).mp hpa j c hx
            exact hne (by rw [hac, hcb])
      have hrj : r j ≠ none := by rw [hbj]; simp
      exact (findFree_none n x r hf j ⟨hxj, hrj⟩).elim
    · rintro ⟨d, hd, _⟩
      cases hd
  · intro x hnc hns i hf ih hcomp a
    obtain ⟨hpi, hri⟩ := findFree_spec n x r i hf
    have hcomp' : compatible (fixAt i x (rBit r i)) r = true :=
      compatible_fixAt hcomp hpi hri
    rw [cubeDiff_of_some hnc hns hf]
    constructor
    · intro h
      rw [Bool.and_eq_true] at h
      obtain ⟨hxa, hrb⟩ := h
      by_cases hai : a i = rBit r i
      · have hpa : inCube (fixAt i x (rBit r i)) a = true :=
          (inCube_fixAt_iff hpi (rBit r i) a).mpr ⟨hai, hxa⟩
        have hpre : (inCube (fixAt i x (rBit r i)) a && !inCube r a) = true := by
          rw [Bool.and_eq_true]
          exact ⟨hpa, hrb⟩
        obtain ⟨d, hd, hda⟩ := (ih hcomp' a).mp hpre
        exact ⟨d, List.mem_cons_of_mem _ hd, hda⟩
      · have hai' : a i = !rBit r i := by
          cases h1 : a i <;> cases h2 : rBit r i <;> simp_all
        refine ⟨fixAt i x (!rBit r i), List.mem_cons_self, ?_⟩
        exact (inCube_fixAt_iff hpi (!rBit r i) a).mpr ⟨hai', hxa⟩
    · rintro ⟨d, hd, hda⟩
      rw [List.mem_cons] at hd
      rcases hd with h | h
      · subst h
        have hmem : fixAt i x (!rBit r i) ∈ cubeDiff n x r := by
          rw [cubeDiff_of_some hnc hns hf]
          exact List.mem_cons_self
        have hxa := cubeDiff_subset_p n r x _ hmem a hda
        have hnr := cubeDiff_not_in_r n r x _ hmem a hda
        rw [Bool.and_eq_true]
        exact ⟨hxa, by rw [hnr]; rfl⟩
      · have hres := (ih hcomp' a).mpr ⟨d, h, hda⟩
        rw [Bool.and_eq_true] at hres
        obtain ⟨hpa, hrb⟩ := hres
        obtain ⟨_, hxa⟩ := (inCube_fixAt_iff hpi (rBit r i) a).mp hpa
        rw [Bool.and_eq_true]
        exact ⟨hxa, hrb⟩

/-- **Disjunción por pares**: dos cubos distintos de la familia no comparten puntos. -/
theorem cubeDiff_pairwise_disjoint (n : Nat) (r : Fin n → Option Bool) :
    ∀ p : Fin n → Option Bool, ∀ d₁ ∈ cubeDiff n p r, ∀ d₂ ∈ cubeDiff n p r,
      d₁ ≠ d₂ → ∀ a : Assignment n, ¬ (inCube d₁ a = true ∧ inCube d₂ a = true) := by
  apply cubeDiff.induct n r (fun p => ∀ d₁ ∈ cubeDiff n p r, ∀ d₂ ∈ cubeDiff n p r,
    d₁ ≠ d₂ → ∀ a : Assignment n, ¬ (inCube d₁ a = true ∧ inCube d₂ a = true))
  · intro x hc d₁ h₁ d₂ h₂ hne a
    rw [cubeDiff_of_not_compatible hc] at h₁ h₂
    rw [List.mem_singleton] at h₁ h₂
    subst h₁
    subst h₂
    exact absurd rfl hne
  · intro x hnc hs d₁ h₁
    rw [cubeDiff_of_subset hnc hs] at h₁
    cases h₁
  · intro x hnc hns hf d₁ h₁
    rw [cubeDiff_of_none hnc hns hf] at h₁
    cases h₁
  · intro x hnc hns i hf ih d₁ h₁ d₂ h₂ hne a
    obtain ⟨hpi, hri⟩ := findFree_spec n x r i hf
    have hpfi : fixAt i x (rBit r i) i = some (rBit r i) := fixAt_self _ _ _
    rw [cubeDiff_of_some hnc hns hf] at h₁ h₂
    rw [List.mem_cons] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) hne
    · subst h₁
      have hfix := cubeDiff_fixes n r (fixAt i x (rBit r i)) d₂ h₂ i (rBit r i) hpfi
      rintro ⟨ha1, ha2⟩
      have h1 : a i = !rBit r i := ((inCube_fixAt_iff hpi (!rBit r i) a).mp ha1).1
      have h2 : a i = rBit r i := (inCube_eq_true d₂ a).mp ha2 i (rBit r i) hfix
      rw [h1] at h2
      cases b : rBit r i <;> simp [b] at h2
    · subst h₂
      have hfix := cubeDiff_fixes n r (fixAt i x (rBit r i)) d₁ h₁ i (rBit r i) hpfi
      rintro ⟨ha1, ha2⟩
      have h1 : a i = !rBit r i := ((inCube_fixAt_iff hpi (!rBit r i) a).mp ha2).1
      have h2 : a i = rBit r i := (inCube_eq_true d₁ a).mp ha1 i (rBit r i) hfix
      rw [h1] at h2
      cases b : rBit r i <;> simp [b] at h2
    · exact ih d₁ h₁ d₂ h₂ hne a

/-- La familia no tiene repeticiones (consecuencia de la disjunción por pares). -/
theorem cubeDiff_nodup (n : Nat) (r : Fin n → Option Bool) :
    ∀ p : Fin n → Option Bool, (cubeDiff n p r).Nodup := by
  apply cubeDiff.induct n r (fun p => (cubeDiff n p r).Nodup)
  · intro x hc
    rw [cubeDiff_of_not_compatible hc]
    simp
  · intro x hnc hs
    rw [cubeDiff_of_subset hnc hs]
    exact List.nodup_nil
  · intro x hnc hns hf
    rw [cubeDiff_of_none hnc hns hf]
    exact List.nodup_nil
  · intro x hnc hns i hf ih
    rw [cubeDiff_of_some hnc hns hf, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hmem
    obtain ⟨hpi, hri⟩ := findFree_spec n x r i hf
    have hpfi : fixAt i x (rBit r i) i = some (rBit r i) := fixAt_self _ _ _
    have h1 := cubeDiff_fixes n r (fixAt i x (rBit r i)) (fixAt i x (!rBit r i)) hmem
      i (rBit r i) hpfi
    rw [fixAt_self] at h1
    have h2 : (!rBit r i) = rBit r i := Option.some.inj h1
    cases b : rBit r i <;> simp [b] at h2

/-! ## Lema 3.2: cota de tamaño de una diferencia -/

/-- **Lema 3.2** (cota de tamaño): si `Q(p) ∩ Q(r) ≠ ∅`, `CubeDiff` emite a lo sumo
`|supp(r) \ supp(p)| = diffCount n p r` subcubos. -/
theorem cubeDiff_length (n : Nat) (r : Fin n → Option Bool) :
    ∀ p : Fin n → Option Bool, compatible p r = true →
      (cubeDiff n p r).length ≤ diffCount n p r := by
  apply cubeDiff.induct n r (fun p => compatible p r = true →
    (cubeDiff n p r).length ≤ diffCount n p r)
  · intro x hc hcomp
    have hcf : compatible x r = false := by
      cases h : compatible x r with
      | true => rw [h] at hc; simp at hc
      | false => rfl
    rw [hcf] at hcomp
    exact Bool.noConfusion hcomp
  · intro x hnc hs hcomp
    rw [cubeDiff_of_subset hnc hs]
    exact Nat.zero_le _
  · intro x hnc hns hf hcomp
    rw [cubeDiff_of_none hnc hns hf]
    exact Nat.zero_le _
  · intro x hnc hns i hf ih hcomp
    obtain ⟨hpi, hri⟩ := findFree_spec n x r i hf
    have hcomp' : compatible (fixAt i x (rBit r i)) r = true :=
      compatible_fixAt hcomp hpi hri
    have hle := ih hcomp'
    have hfix : diffCount n (fixAt i x (rBit r i)) r + 1 = diffCount n x r :=
      diffCount_fixAt n x r i hpi hri
    rw [cubeDiff_of_some hnc hns hf, List.length_cons]
    omega

/-- **Corrección incondicional de Alg. 1**: `cubeDiff p r` cubre exactamente
`Q(p) \ Q(r)` en todos los casos — también si `Q(p) ∩ Q(r) = ∅`, donde el algoritmo
devuelve `[p]` y vale `Q(p) \ Q(r) = Q(p)`. -/
theorem cubeDiff_covers_all (n : Nat) (r : Fin n → Option Bool) :
    ∀ p : Fin n → Option Bool,
      covers (cubeDiff n p r) (fun a => inCube p a && !inCube r a) := by
  apply cubeDiff.induct n r
    (fun p => covers (cubeDiff n p r) (fun a => inCube p a && !inCube r a))
  · intro x hc a
    rw [cubeDiff_of_not_compatible hc]
    have hcf : compatible x r = false := by
      cases h : compatible x r with
      | true => rw [h] at hc; simp at hc
      | false => rfl
    constructor
    · intro h
      rw [Bool.and_eq_true] at h
      exact ⟨x, List.mem_cons_self, h.1⟩
    · rintro ⟨d, hd, hda⟩
      rw [List.mem_singleton] at hd
      rw [hd] at hda
      rw [Bool.and_eq_true]
      refine ⟨hda, ?_⟩
      cases hr : inCube r a with
      | false => rfl
      | true =>
          exfalso
          have hcontra := (compatible_iff_exists x r).mpr ⟨a, hda, hr⟩
          rw [hcf] at hcontra
          exact Bool.noConfusion hcontra
  · intro x hnc hs a
    rw [cubeDiff_of_subset hnc hs]
    constructor
    · intro h
      rw [Bool.and_eq_true] at h
      obtain ⟨hpa, hrb⟩ := h
      have hra := cubeSubset_spec hs a hpa
      rw [hra] at hrb
      exact Bool.noConfusion hrb
    · rintro ⟨d, hd, _⟩
      cases hd
  · intro x hnc hns hf a
    have hcomp : compatible x r = true := by
      cases h : compatible x r <;> simp_all
    rw [cubeDiff_of_none hnc hns hf]
    constructor
    · intro h
      rw [Bool.and_eq_true] at h
      obtain ⟨hpa, hrb⟩ := h
      have hra : inCube r a = false := by
        cases hri : inCube r a with
        | false => rfl
        | true => rw [hri] at hrb; exact Bool.noConfusion hrb
      have hex : ∃ j : Fin n, ∃ b : Bool, r j = some b ∧ a j ≠ b := by
        apply Classical.byContradiction
        intro hno
        have hall : ∀ j : Fin n, ∀ b : Bool, r j = some b → a j = b := by
          intro j b hj
          by_cases hab : a j = b
          · exact hab
          · exact absurd ⟨j, b, hj, hab⟩ hno
        have h1 : inCube r a = true := (inCube_eq_true r a).mpr hall
        rw [hra] at h1
        exact Bool.noConfusion h1
      obtain ⟨j, b, hbj, hne⟩ := hex
      have hxj : x j = none := by
        cases hx : x j with
        | none => rfl
        | some c =>
            exfalso
            have hcb : c = b := (compatible_eq_true x r).mp hcomp j c b hx hbj
            have hac : a j = c := (inCube_eq_true x a).mp hpa j c hx
            exact hne (by rw [hac, hcb])
      have hrj : r j ≠ none := by rw [hbj]; simp
      exact (findFree_none n x r hf j ⟨hxj, hrj⟩).elim
    · rintro ⟨d, hd, _⟩
      cases hd
  · intro x hnc hns i hf ih a
    have hcomp : compatible x r = true := by
      cases h : compatible x r <;> simp_all
    obtain ⟨hpi, hri⟩ := findFree_spec n x r i hf
    have hcomp' : compatible (fixAt i x (rBit r i)) r = true :=
      compatible_fixAt hcomp hpi hri
    rw [cubeDiff_of_some hnc hns hf]
    constructor
    · intro h
      rw [Bool.and_eq_true] at h
      obtain ⟨hxa, hrb⟩ := h
      by_cases hai : a i = rBit r i
      · have hpa : inCube (fixAt i x (rBit r i)) a = true :=
          (inCube_fixAt_iff hpi (rBit r i) a).mpr ⟨hai, hxa⟩
        have hpre : (inCube (fixAt i x (rBit r i)) a && !inCube r a) = true := by
          rw [Bool.and_eq_true]
          exact ⟨hpa, hrb⟩
        obtain ⟨d, hd, hda⟩ := (ih a).mp hpre
        exact ⟨d, List.mem_cons_of_mem _ hd, hda⟩
      · have hai' : a i = !rBit r i := by
          cases h1 : a i <;> cases h2 : rBit r i <;> simp_all
        refine ⟨fixAt i x (!rBit r i), List.mem_cons_self, ?_⟩
        exact (inCube_fixAt_iff hpi (!rBit r i) a).mpr ⟨hai', hxa⟩
    · rintro ⟨d, hd, hda⟩
      rw [List.mem_cons] at hd
      rcases hd with h | h
      · subst h
        have hmem : fixAt i x (!rBit r i) ∈ cubeDiff n x r := by
          rw [cubeDiff_of_some hnc hns hf]
          exact List.mem_cons_self
        have hxa := cubeDiff_subset_p n r x _ hmem a hda
        have hnr := cubeDiff_not_in_r n r x _ hmem a hda
        rw [Bool.and_eq_true]
        exact ⟨hxa, by rw [hnr]; rfl⟩
      · have hres := (ih a).mpr ⟨d, h, hda⟩
        rw [Bool.and_eq_true] at hres
        obtain ⟨hpa, hrb⟩ := hres
        obtain ⟨_, hxa⟩ := (inCube_fixAt_iff hpi (rBit r i) a).mp hpa
        rw [Bool.and_eq_true]
        exact ⟨hxa, hrb⟩

end Riveros.SAT
