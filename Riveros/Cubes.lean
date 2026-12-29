import Riveros.Parity

/-!
# F2 — Subcubos: Lema 6.1, Teorema 6.2 y Corolario 6.3

Fuente: O. Riveros, *COVERTRACE-SAT: compilación por subcubos disjuntos* §6.1–6.2:

- **Lema 6.1**: ningún subcubo con una coordenada libre es monocromático para la paridad.
- **Teorema 6.2**: toda cobertura disjunta de `O_n = {x : par(x) = 1}` por subcubos tiene
  exactamente `2^{n-1}` cubos, y todos son puntos.
- **Corolario 6.3**: lo mismo para `U(F_n)` (la región prohibida de la CNF de la paridad).

Cada patrón `p : Fin n → Option Bool` es un subcubo `Q(p)`; `covers U S` dice que la unión
de los cubos de `U` es el soporte de `S` (ida y vuelta). La demostración no usa la
disyunción de los cubos: la cota es válida para toda cobertura (la disjunción solo se
necesita para que el volumen sume, no para el cardinal).

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Subcubos -/

/-- Un subcubo por patrón: `p i = some b` fija la coordenada `i` a `b`; `none` la deja libre
(Def. 2.2 de COVERTRACE). -/
def inCube {n : Nat} (p : Fin n → Option Bool) (a : Assignment n) : Bool :=
  allFin n (fun i => match p i with
    | none => true
    | some b => a i == b)

theorem inCube_eq_true {n : Nat} (p : Fin n → Option Bool) (a : Assignment n) :
    inCube p a = true ↔ ∀ i : Fin n, ∀ b : Bool, p i = some b → a i = b := by
  rw [inCube, allFin_eq_true]
  constructor
  · intro h i b hb
    have hi := h i
    rw [hb] at hi
    simpa using hi
  · intro h i
    cases hp : p i with
    | none => rfl
    | some b =>
        have := h i b hp
        rw [this]
        simp

/-- Punto de un subcubo: rellena cada `none` con `false`. -/
def fill {n : Nat} (p : Fin n → Option Bool) : Assignment n :=
  fun i => match p i with
    | some b => b
    | none => false

theorem inCube_fill {n : Nat} (p : Fin n → Option Bool) : inCube p (fill p) = true := by
  rw [inCube_eq_true]
  intro i b hb
  simp [fill, hb]

/-- Un subcubo sin coordenadas libres fija `p` por completo. -/
theorem eq_some_fill {n : Nat} {p : Fin n → Option Bool} (h : ∀ i, p i ≠ none) :
    p = fun i => some (fill p i) := by
  funext i
  cases hp : p i with
  | none => exact absurd hp (h i)
  | some b => simp [fill, hp]

theorem inCube_singleton {n : Nat} {p : Fin n → Option Bool} (h : ∀ i, p i ≠ none)
    (a : Assignment n) (ha : inCube p a = true) : a = fill p := by
  rw [inCube_eq_true] at ha
  funext i
  cases hp : p i with
  | none => exact absurd hp (h i)
  | some b =>
      have := ha i b hp
      simp [fill, hp, this]

/-! ## Lema 6.1: la paridad no es monocromática en cubos con coordenada libre -/

/-- Voltear una coordenada libre deja el cubo invariante. -/
theorem inCube_flipAt {n : Nat} {p : Fin n → Option Bool} {i : Fin n} (hfree : p i = none)
    (a : Assignment n) (ha : inCube p a = true) :
    inCube p (flipAt i a) = true := by
  rw [inCube_eq_true] at ha ⊢
  intro j b hb
  have hji : j ≠ i := by
    intro h
    subst h
    rw [hfree] at hb
    cases hb
  have hflip : flipAt i a j = a j := by simp [flipAt, hji]
  rw [hflip]
  exact ha j b hb

/-- **Lema 6.1**: si `p` tiene una coordenada libre, `Q(p)` contiene puntos de las dos
paridades. -/
theorem cube_not_monochromatic {n : Nat} (p : Fin n → Option Bool) (i : Fin n)
    (hfree : p i = none) :
    ∃ a b : Assignment n, inCube p a = true ∧ inCube p b = true ∧ parity a ≠ parity b := by
  refine ⟨fill p, flipAt i (fill p), inCube_fill p, ?_, ?_⟩
  · exact inCube_flipAt hfree (fill p) (inCube_fill p)
  · rw [parity_flipAt]
    cases parity (fill p) <;> decide

/-! ## Cobertura por subcubos y conteo -/

/-- `U` cubre el soporte de `S`: `a` está en el soporte sii está en algún cubo de `U`. -/
def covers {n : Nat} (U : List (Fin n → Option Bool)) (S : Assignment n → Bool) : Prop :=
  ∀ a : Assignment n, S a = true ↔ ∃ p ∈ U, inCube p a = true

/-- Lema de conteo: una lista sin repeticiones contenida en otra es más corta. -/
theorem length_le_of_nodup_subset {α : Type} : (l₁ l₂ : List α) →
    l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: t, [], _, hsub => by
      have hx : x ∈ ([] : List α) := hsub x (by simp)
      cases hx
  | x :: t, y :: s, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hxnot, hnd_t⟩ := hnd
      have hxmem : x ∈ (y :: s) := hsub x (by simp)
      obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hxmem
      have hlen : (pre ++ post).length + 1 = (y :: s).length := by
        have h1 : (y :: s).length = (pre ++ x :: post).length := by rw [hsplit]
        rw [h1, List.length_append, List.length_append]
        simp
        omega
      have hsub' : ∀ z ∈ t, z ∈ pre ++ post := by
        intro z hz
        have hzmem : z ∈ (y :: s) := hsub z (by simp [hz])
        rw [hsplit, List.mem_append, List.mem_cons] at hzmem
        rcases hzmem with h | rfl | h2
        · exact List.mem_append.mpr (Or.inl h)
        · exact absurd hz hxnot
        · exact List.mem_append.mpr (Or.inr h2)
      have ih : t.length ≤ (pre ++ post).length :=
        length_le_of_nodup_subset t (pre ++ post) hnd_t hsub'
      rw [List.length_cons, ← hlen]
      omega

/-- Una función inyectiva sobre los elementos de una lista sin repeticiones produce una
lista sin repeticiones. -/
theorem nodup_map_of_inj_on {α β : Type} (f : α → β) :
    (l : List α) → l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnd, hinj => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hanot, hnd_t⟩ := hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_of_inj_on f t hnd_t (fun x hx y hy => hinj x (by simp [hx])
        y (by simp [hy]))⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      have hab : a = b := hinj a (by simp) b (by simp [hb]) hfb.symm
      exact hanot (hab ▸ hb)

/-- **Teorema 6.2**: toda cobertura `U` de `O_n` por subcubos (sin repeticiones en `U`)
usa exactamente `2^{n-1}` cubos, y todos son puntos (sin coordenadas libres).
Nota [METAFORMAL]: la disyunción de los cubos no se usa; basta `U.Nodup`. -/
theorem dsop_parity_exact {n : Nat} (hn : 1 ≤ n)
    (U : List (Fin n → Option Bool)) (hnd : U.Nodup) (hcov : covers U parity) :
    U.length = 2 ^ (n - 1) ∧ ∀ p ∈ U, ∀ i, p i ≠ none := by
  -- Paso 1: ningún cubo de `U` tiene coordenada libre (Lema 6.1 + cobertura)
  have hpt : ∀ p ∈ U, ∀ i, p i ≠ none := by
    intro p hp i hfree
    obtain ⟨a, b, ha, hb, hne⟩ := cube_not_monochromatic p i hfree
    have hpa : parity a = true := (hcov a).mpr ⟨p, hp, ha⟩
    have hpb : parity b = true := (hcov b).mpr ⟨p, hp, hb⟩
    exact hne (hpa.trans hpb.symm)
  -- Paso 2: `fill` es inyectiva sobre `U`, luego `U.map fill` no tiene repeticiones
  have hinj : ∀ p ∈ U, ∀ q ∈ U, fill p = fill q → p = q := by
    intro p hp q hq hfill
    rw [eq_some_fill (hpt p hp), eq_some_fill (hpt q hq), hfill]
  have hnodup : (U.map (@fill n)).Nodup := nodup_map_of_inj_on fill U hnd hinj
  -- Paso 3: los puntos cubiertos son todos de paridad impar
  have hsub : ∀ a ∈ U.map (@fill n), a ∈ oddAssignments n := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    rw [oddAssignments, List.mem_filter]
    refine ⟨mem_allAssignments n (fill p), ?_⟩
    exact (hcov (fill p)).mpr ⟨p, hp, inCube_fill p⟩
  -- Paso 4: cota superior `|U| ≤ |O_n|`
  have hodd : (oddAssignments n).Nodup := List.Pairwise.filter _ (nodup_allAssignments n)
  have hcard : (oddAssignments n).length = 2 ^ (n - 1) := satCount_parity hn
  have hle : (U.map (@fill n)).length ≤ (oddAssignments n).length :=
    length_le_of_nodup_subset (U.map fill) (oddAssignments n) hnodup hsub
  rw [List.length_map, hcard] at hle
  -- Paso 5: cota inferior `|O_n| ≤ |U|`: cada `a ∈ O_n` es el punto de su cubo
  have hsub2 : ∀ a ∈ oddAssignments n, a ∈ U.map (@fill n) := by
    intro a ha
    rw [oddAssignments, List.mem_filter] at ha
    obtain ⟨p, hp, hcine⟩ := (hcov a).mp ha.2
    rw [List.mem_map]
    exact ⟨p, hp, (inCube_singleton (hpt p hp) a hcine).symm⟩
  have hlow : (oddAssignments n).length ≤ (U.map (@fill n)).length :=
    length_le_of_nodup_subset (oddAssignments n) (U.map fill) hodd hsub2
  rw [hcard, List.length_map] at hlow
  exact ⟨by omega, hpt⟩

/-- **Corolario 6.3 (fragmentación de COVERTRACE en la paridad)**: para `F_n` la CNF de la
paridad, cualquier cobertura de `U(F_n)` por subcubos tiene exactamente `2^{n-1}` cubos,
todos puntos. -/
theorem covertrace_parity_fragmentation {n : Nat} (hn : 1 ≤ n)
    (U : List (Fin n → Option Bool)) (hnd : U.Nodup)
    (hcov : covers U (fun a => falsifies (parityCNF n) a)) :
    U.length = 2 ^ (n - 1) ∧ ∀ p ∈ U, ∀ i, p i ≠ none := by
  have hcov' : covers U parity := by
    intro a
    have h := hcov a
    have hf : (fun a : Assignment n => falsifies (parityCNF n) a) a = parity a :=
      falsifies_parityCNF a
    rw [hf] at h
    exact h
  exact dsop_parity_exact hn U hnd hcov'

end Riveros.SAT
