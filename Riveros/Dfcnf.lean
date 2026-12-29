import Riveros.Query

/-!
# P4.2 / P4.6 — Cláusula ancha y dualidad DSOP ↔ DF-CNF (Teo. 4.3, Cor. 4.4)

Fuente: O. Riveros,
- *Consultas comprimidas sobre la Ecuación SAT*, §4.2 (Teo. 4.3: `χ⊔(U(F)) = min{K :
  ∃ G DF-CNF con K cláusulas y G ≡ F}`; Cor. 4.4: acarreo cero);
- *Complejidad de representaciones de la Ecuación SAT*, §3.2 (Teo. 3.3: cláusula ancha).

La cláusula de un patrón (`cubeClause`) es la adjunta de `clausePattern`:

  `clausePattern (cubeClause u) = u`,  `cubeClause (clausePattern C) = C`

de modo que `clauseFalse (cubeClause u) = inCube u`: los términos de la DSOP son las
cláusulas de la DF-CNF.

Contenido:

- **`clausePattern_cubeClause`**, **`cubeClause_clausePattern`**: adjunción.
- **`clauseFalse_cubeClause`**, **`falsifies_map_cubeClause`**: `falsifies (U.map cubeClause)
  = cov n U`.
- `isDfcnf`, `chiDsop`, `chiDfcnf`.
- **`cover_to_dfcnf`** y **`dfcnf_to_cover`**: las dos direcciones de Teo. 4.3.
- **`chiDsop_iff_chiDfcnf`**: los dos mínimos coinciden (`χ⊔(g) = K` sii existe DF-CNF
  con `K` cláusulas «mínima»).
- **`mask_eq_sum_of_cover`** (Cor. 4.4): `S(F) = Σ_{u ∈ U} S_{C_u}` como suma aritmética
  (sin acarreos) para una cobertura disjunta.
- **`clause_isDsop`** (Teo. 3.3): `U(C) = Q(p(C))` es un solo cubo, con `χ⊔(U(C)) = 1` y
  `#SAT(C) = 2^n − 2^{|M_C|}`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## La cláusula de un patrón -/

/-- Cláusula de un patrón (dual de `clausePattern`): contiene exactamente los literales
que se vuelven falsos en `u` (`u_i = 0 ↦ x_i`, `u_i = 1 ↦ ¬x_i`, `u_i = ∗ ↦` ausente). -/
def cubeClause {n : Nat} (u : Pat n) : Clause n :=
  fun i => match u i with
    | none => none
    | some b => some (if b then .neg else .pos)

theorem clausePattern_cubeClause {n : Nat} (u : Pat n) : clausePattern (cubeClause u) = u := by
  funext i
  cases hu : u i with
  | none => simp [cubeClause, clausePattern, hu]
  | some b =>
      cases b <;> simp [cubeClause, clausePattern, hu, reqBit]

theorem cubeClause_clausePattern {n : Nat} (C : Clause n) :
    cubeClause (clausePattern C) = C := by
  funext i
  cases hC : C i with
  | none => simp [clausePattern, cubeClause, hC]
  | some s => cases s <;> simp [clausePattern, cubeClause, reqBit, hC]

/-- La cláusula de un patrón se falsifica exactamente en su cubo. -/
theorem clauseFalse_cubeClause {n : Nat} (u : Pat n) :
    clauseFalse (cubeClause u) = inCube u := by
  rw [clauseFalse_eq_inCube, clausePattern_cubeClause]

/-- `falsifies` de la familia de cláusulas de `U` es la cobertura `Cov(U)`. -/
theorem falsifies_map_cubeClause (n : Nat) (U : List (Pat n)) (a : Assignment n) :
    falsifies (U.map cubeClause) a = cov n U a := by
  apply bool_eq_of_iff
  rw [falsifies_eq_true, cov_eq_true_iff]
  constructor
  · rintro ⟨C, hC, hfa⟩
    rw [List.mem_map] at hC
    obtain ⟨u, hu, rfl⟩ := hC
    rw [clauseFalse_cubeClause] at hfa
    exact ⟨u, hu, hfa⟩
  · rintro ⟨u, hu, hia⟩
    exact ⟨cubeClause u, List.mem_map.mpr ⟨u, hu, rfl⟩, by
      rw [clauseFalse_cubeClause]; exact hia⟩

/-- `falsifies` de los patrones de una CNF es la cobertura de esa familia. -/
theorem falsifies_map_clausePattern (n : Nat) (G : CNF n) (a : Assignment n) :
    falsifies G a = cov n (G.map clausePattern) a := by
  apply bool_eq_of_iff
  rw [falsifies_eq_true, cov_eq_true_iff]
  constructor
  · rintro ⟨C, hC, hfa⟩
    exact ⟨clausePattern C, List.mem_map.mpr ⟨C, hC, rfl⟩,
      (clauseFalse_eq_inCube (C := C)) ▸ hfa⟩
  · rintro ⟨p, hp, hia⟩
    rw [List.mem_map] at hp
    obtain ⟨C, hC, rfl⟩ := hp
    exact ⟨C, hC, (clauseFalse_eq_inCube (C := C)) ▸ hia⟩

/-! ## DF-CNF, cobertura y las dos medidas -/

/-- Una CNF es una **DF-CNF** si los cubos de sus cláusulas son disjuntos dos a dos (en
nuestra representación las cláusulas nunca son tautológicas: hay a lo sumo un literal por
variable). -/
def isDfcnf (n : Nat) (G : CNF n) : Prop :=
  ∀ C₁ ∈ G, ∀ C₂ ∈ G, C₁ ≠ C₂ → ∀ a : Assignment n,
    ¬ (inCube (clausePattern C₁) a = true ∧ inCube (clausePattern C₂) a = true)

/-- `U` es una cobertura disjunta de `g` de tamaño `K`. -/
def chiDsop (n : Nat) (g : Assignment n → Bool) (K : Nat) : Prop :=
  ∃ U : List (Pat n), U.length = K ∧ disjFam n U ∧ covers U g

/-- Existe una DF-CNF de `K` cláusulas que falsifica exactamente `g`. -/
def chiDfcnf (n : Nat) (g : Assignment n → Bool) (K : Nat) : Prop :=
  ∃ G : CNF n, G.length = K ∧ G.Nodup ∧ isDfcnf n G ∧ ∀ a, falsifies G a = g a

theorem disjFam_of_pairwise {n : Nat} {U : List (Pat n)} (hnd : U.Nodup)
    (hp : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → ∀ a : Assignment n,
      ¬ (inCube p a = true ∧ inCube q a = true)) :
    disjFam n U := by
  refine ⟨hnd, ?_⟩
  intro a
  apply Classical.byContradiction
  intro hgt
  have h2 : 2 ≤ (U.filter (fun d => inCube d a)).length :=
    Nat.succ_le_of_lt (Nat.lt_of_not_le hgt)
  obtain ⟨p, hp', q, hq', hpq⟩ :=
    exists_pair_of_two_le _ (List.Pairwise.filter _ hnd) h2
  rw [List.mem_filter] at hp' hq'
  exact hp p hp'.1 q hq'.1 hpq a ⟨hp'.2, hq'.2⟩

/-! ## Teo. 4.3: la dualidad -/

/-- **Teo. 4.3 (ida)**: de una cobertura disjunta se construye una DF-CNF equivalente con
el mismo número de cláusulas; cada cláusula `C_u` tiene `Q(p(C_u)) = Q(u)`. -/
theorem cover_to_dfcnf {n : Nat} {U : List (Pat n)} {g : Assignment n → Bool}
    (hU : disjFam n U) (hcov : covers U g) :
    (U.map cubeClause).length = U.length
      ∧ (U.map cubeClause).Nodup
      ∧ isDfcnf n (U.map cubeClause)
      ∧ ∀ a, falsifies (U.map cubeClause) a = g a := by
  refine ⟨List.length_map _, ?_, ?_, ?_⟩
  · exact List.Pairwise.map cubeClause (fun u v hne heq => hne (by
      have h := congrArg clausePattern heq
      rwa [clausePattern_cubeClause, clausePattern_cubeClause] at h)) hU.1
  · intro C₁ h₁ C₂ h₂ hne a ⟨h1a, h2a⟩
    rw [List.mem_map] at h₁ h₂
    obtain ⟨u, hu, rfl⟩ := h₁
    obtain ⟨v, hv, rfl⟩ := h₂
    rw [clausePattern_cubeClause] at h1a h2a
    have huv : u ≠ v := fun huv => hne (by rw [huv])
    exact pairDisj_of_disjFam hU u hu v hv huv a ⟨h1a, h2a⟩
  · intro a
    rw [falsifies_map_cubeClause]
    apply bool_eq_of_iff
    rw [cov_eq_true_iff]
    exact (hcov a).symm

/-- **Teo. 4.3 (vuelta)**: de una DF-CNF equivalente se obtiene una cobertura disjunta con
el mismo número de cláusulas. -/
theorem dfcnf_to_cover {n : Nat} {G : CNF n} {g : Assignment n → Bool}
    (hnd : G.Nodup) (hdf : isDfcnf n G) (heq : ∀ a, falsifies G a = g a) :
    (G.map clausePattern).length = G.length
      ∧ disjFam n (G.map clausePattern)
      ∧ covers (G.map clausePattern) g := by
  refine ⟨List.length_map _, ?_, ?_⟩
  · apply disjFam_of_pairwise
    · exact List.Pairwise.map clausePattern (fun C₁ C₂ hne heq' => hne (by
        have h := congrArg cubeClause heq'
        rwa [cubeClause_clausePattern, cubeClause_clausePattern] at h)) hnd
    · intro p hp q hq hpq a ⟨hpa, hqa⟩
      rw [List.mem_map] at hp hq
      obtain ⟨C₁, hC₁, rfl⟩ := hp
      obtain ⟨C₂, hC₂, rfl⟩ := hq
      exact hdf C₁ hC₁ C₂ hC₂ (fun h => hpq (by rw [h])) a ⟨hpa, hqa⟩
  · intro a
    rw [← cov_eq_true_iff]
    rw [← falsifies_map_clausePattern n G a, heq a]

/-- **Teo. 4.3**: la medida `χ⊔` de `g` y el mínimo sobre DF-CNFs coinciden, en la forma
de la equivalencia de existencias para cada `K`. -/
theorem chiDsop_iff_chiDfcnf (n : Nat) (g : Assignment n → Bool) (K : Nat) :
    chiDsop n g K ↔ chiDfcnf n g K := by
  constructor
  · rintro ⟨U, hlen, hU, hcov⟩
    obtain ⟨h1, h2, h3, h4⟩ := cover_to_dfcnf (g := g) hU hcov
    refine ⟨U.map cubeClause, ?_, h2, h3, h4⟩
    rw [h1, hlen]
  · rintro ⟨G, hlen, hnd, hdf, heq⟩
    obtain ⟨h1, h2, h3⟩ := dfcnf_to_cover hnd hdf heq
    exact ⟨G.map clausePattern, by rw [h1, hlen], h2, h3⟩

/-! ## Teo. 4.3 en forma de mínimo -/

/-- `χ⊔(g) = K` en forma de **mínimo**: `K` es alcanzable y ninguna cota menor lo es. -/
def chiDsopMin (n : Nat) (g : Assignment n → Bool) (K : Nat) : Prop :=
  chiDsop n g K ∧ ∀ K' : Nat, K' < K → ¬ chiDsop n g K'

/-- **Teo. 4.3 en forma de mínimo**: el mínimo sobre coberturas disjuntas coincide con el
mínimo sobre DF-CNFs equivalentes. -/
theorem chiDsopMin_iff (n : Nat) (g : Assignment n → Bool) (K : Nat) :
    chiDsopMin n g K
      ↔ (chiDfcnf n g K ∧ ∀ K' : Nat, K' < K → ¬ chiDfcnf n g K') := by
  unfold chiDsopMin
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(chiDsop_iff_chiDfcnf n g K).mp h1, ?_⟩
    intro K' hK' hc
    exact h2 K' hK' ((chiDsop_iff_chiDfcnf n g K').mpr hc)
  · rintro ⟨h1, h2⟩
    refine ⟨(chiDsop_iff_chiDfcnf n g K).mpr h1, ?_⟩
    intro K' hK' hc
    exact h2 K' hK' ((chiDsop_iff_chiDfcnf n g K').mp hc)

/-! ## Cor. 4.4: acarreo cero -/

/-- Suma de `powSum` sobre una `flatMap`. -/
theorem powSum_flatMap : (α : Type) → (f : α → List Nat) → (U : List α) →
    powSum (U.flatMap f) = (U.map (fun u => powSum (f u))).sum
  | _, _, [] => rfl
  | _, f, u :: t => by
      rw [List.flatMap_cons, powSum_append, List.map_cons, List.sum_cons,
        powSum_flatMap _ f t]

/-- **Cor. 4.4**: para una cobertura disjunta de `U(F)`, la Ecuación SAT es la suma
aritmética de las máscaras de las cláusulas de los cubos (sin acarreos). -/
theorem mask_eq_sum_of_cover {n : Nat} (F : CNF n) {U : List (Pat n)} (hU : disjFam n U)
    (hcov : ∀ a, cov n U a = falsifies F a) :
    mask n (falsifies F)
      = (U.map (fun u => mask n (clauseFalse (cubeClause u)))).sum := by
  -- listas de posiciones
  have hL : mask n (falsifies F) = powSum (((allAssignments n).filter (cov n U)).map pos) := by
    show powSum (((allAssignments n).filter (falsifies F)).map pos) = _
    have hf : (allAssignments n).filter (falsifies F) = (allAssignments n).filter (cov n U) := by
      apply List.filter_congr
      intro a _
      exact (hcov a).symm
    rw [hf]
  have hU_u : ∀ u : Pat n, mask n (clauseFalse (cubeClause u)) = mask n (inCube u) := by
    intro u
    rw [clauseFalse_cubeClause]
  have hfun : ∀ u : Pat n,
      mask n (inCube u) = powSum (((allAssignments n).filter (inCube u)).map pos) :=
    fun u => rfl
  rw [hL]
  have hmap : (U.map (fun u => mask n (clauseFalse (cubeClause u))))
      = U.map (fun u => powSum (((allAssignments n).filter (inCube u)).map pos)) := by
    apply List.map_congr_left
    intro u _
    rw [hU_u u, hfun u]
  rw [hmap, ← powSum_flatMap (Pat n) (fun u => ((allAssignments n).filter (inCube u)).map pos) U]
  -- igualdad de conjuntos de exponentes + Nodup
  have hset : ∀ j : Nat,
      j ∈ ((allAssignments n).filter (cov n U)).map pos
        ↔ j ∈ U.flatMap (fun u => ((allAssignments n).filter (inCube u)).map pos) := by
    intro j
    rw [List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [List.mem_filter] at ha
      rw [cov_eq_true_iff] at ha
      obtain ⟨u, hu, hua⟩ := ha.2
      exact ⟨u, hu, List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha.1, hua⟩, rfl⟩⟩
    · rintro ⟨u, hu, hj⟩
      rw [List.mem_map] at hj
      obtain ⟨a, ha, rfl⟩ := hj
      rw [List.mem_filter] at ha
      exact ⟨a, List.mem_filter.mpr ⟨ha.1, (cov_eq_true_iff U a).mpr ⟨u, hu, ha.2⟩⟩, rfl⟩
  have hnd₁ : (((allAssignments n).filter (cov n U)).map pos).Nodup :=
    List.Pairwise.map pos (fun a b hne heq => hne (pos_inj n a b heq))
      (List.Pairwise.filter _ (nodup_allAssignments n))
  have hnd₂ : (U.flatMap (fun u => ((allAssignments n).filter (inCube u)).map pos)).Nodup := by
    apply nodup_flatMap_of (f := fun u => ((allAssignments n).filter (inCube u)).map pos) U hU.1
    · intro u _
      exact List.Pairwise.map pos (fun a b hne heq => hne (pos_inj n a b heq))
        (List.Pairwise.filter _ (nodup_allAssignments n))
    · intro u hu v hv huv d hd e he hde
      -- posiciones distintas de cubos distintos
      rw [List.mem_map] at hd he
      obtain ⟨a, ha, rfl⟩ := hd
      obtain ⟨b, hb, rfl⟩ := he
      rw [List.mem_filter] at ha hb
      have hab : a = b := pos_inj n a b hde
      rw [hab] at ha
      exact pairDisj_of_disjFam hU u hu v hv huv b ⟨ha.2, hb.2⟩
  exact powSum_congr_set _ _ hnd₁ hnd₂ hset

/-! ## Teo. 3.3: cláusula ancha -/

/-- **Teo. 3.3 (P4.2)**: la región prohibida de una cláusula es un solo cubo, así que
`[clausePattern C]` es una DSOP de un término para `clauseFalse C`. -/
theorem clause_isDsop {n : Nat} (C : Clause n) :
    isDsop n [clausePattern C] (clauseFalse C) := by
  refine ⟨?_, by simp, ?_⟩
  · intro a
    constructor
    · intro h
      exact ⟨clausePattern C, List.mem_cons_self,
        (clauseFalse_eq_inCube (C := C)) ▸ h⟩
    · rintro ⟨d, hd, hda⟩
      rw [List.mem_singleton] at hd
      rw [hd] at hda
      exact (clauseFalse_eq_inCube (C := C)) ▸ hda
  · intro p hp q hq hne
    rw [List.mem_singleton] at hp hq
    exact absurd (hp.trans hq.symm) hne

/-- **Teo. 3.3**: `χ⊔(U(C)) = 1` (la cubierta de un cubo tiene un solo término; no puede
tener 0 porque todo cubo es no vacío). -/
theorem chiDsop_clause_one {n : Nat} (C : Clause n) :
    chiDsop n (clauseFalse C) 1 :=
  ⟨[clausePattern C], rfl, disjFam_single n (clausePattern C), fun a => by
    constructor
    · intro h
      exact ⟨clausePattern C, List.mem_cons_self,
        (clauseFalse_eq_inCube (C := C)) ▸ h⟩
    · rintro ⟨d, hd, hda⟩
      rw [List.mem_singleton] at hd
      rw [hd] at hda
      exact (clauseFalse_eq_inCube (C := C)) ▸ hda⟩

/-- **Teo. 3.3**: `#SAT(C) = 2^n − 2^{|M_C|}` (una cláusula de ancho `w` prohíbe un cubo
de volumen `2^{n−w}`). -/
theorem clause_satCount {n : Nat} (C : Clause n) :
    satCount n (fun a => !clauseFalse C a) = 2 ^ n - 2 ^ (absentWeights n C).length := by
  have h := satCount_add_complement (n := n) (p := clauseFalse C)
  have h2 := satCount_clauseFalse C
  omega

end Riveros.SAT
