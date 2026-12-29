import Riveros.Dsop

/-!
# P4.5 (parte sin modelo) — Contención de un cubo y verificación de una DSOP

Fuente: O. Riveros, *Complejidad de representaciones de la Ecuación SAT*, §7.1
(Teo. 7.3: contención de un cubo; Cor. 7.4: verificación de una DSOP; Obs. 7.2: la
consulta de cobertura correcta es `¬F ∧ ¬Cov(C)`).

Decisión [METAFORMAL] de la ronda 11: la afirmación «es coNP-completo» es un teorema
*sobre un modelo de computación* (máquinas, tiempo polinómico, reducciones) que este
desarrollo no formaliza; no es censura, es que la clase de complejidad no está definida
en el núcleo. Lo que sí es libre de modelo —y es todo el contenido salvo el vocabulario—
se formaliza aquí:

- **`cubeInUCheck_iff`**: `Q(R) ⊆ U(F)` se decide por enumeración exhaustiva.
- **`not_cubeInU_iff`**: negar la contención es exhibir un testigo
  `a ∈ Q(R)` que satisface `F` (la dirección «en coNP»).
- **`containment_total_iff_unsat`** (ingrediente de dureza): con el cubo total
  `R = Q(all)`, `Q(R) ⊆ U(G)` **es** la insatisfacibilidad de `G`.
- **`covers_iff_covCovers_and_contain`**: `Cov(D) = U(F)` se descompone en la cobertura
  `U(F) ⊆ Cov(D)` (una consulta booleana) y la contención `∀ d ∈ D, Q(d) ⊆ U(F)` (por
  cubo) — la descomposición de Cor. 7.4 / Obs. 7.2.
- **`covCovers_iff_witness`**: el testigo de fallo de la cobertura es
  `a` con `falsifies F a = true` y `cov D a = false` (la consulta correcta `¬F ∧ ¬Cov`).
- **`wrong_query_refutes`**: la consulta equivocada `F ∧ ¬Cov(D)` sí tiene modelos
  aunque `D` cubra `U(F)` (por eso hace falta la correcta).
- **`verifyDsop`**, **`verifyDsop_sound`**, **`verifyDsop_complete`**: verificador por
  enumeración, con las dos direcciones demostradas.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Contención de un cubo en `U(F)` -/

/-- `Q(R) ⊆ U(F)`: toda asignación del cubo `R` falsifica `F`. -/
def cubeInU {n : Nat} (F : CNF n) (R : Pat n) : Prop :=
  ∀ a : Assignment n, inCube R a = true → falsifies F a = true

/-- Chequeo mecánico de `Q(R) ⊆ U(F)` sobre la tabla completa. -/
def cubeInUCheck {n : Nat} (F : CNF n) (R : Pat n) : Bool :=
  (allAssignments n).all (fun a => !inCube R a || falsifies F a)

theorem cubeInUCheck_iff {n : Nat} (F : CNF n) (R : Pat n) :
    cubeInUCheck F R = true ↔ cubeInU F R := by
  rw [cubeInUCheck, List.all_eq_true]
  constructor
  · intro h a ha
    have h1 := h a (mem_allAssignments n a)
    rw [Bool.or_eq_true] at h1
    rcases h1 with h2 | h2
    · rw [ha] at h2
      exact Bool.noConfusion h2
    · exact h2
  · intro h a _
    rw [Bool.or_eq_true]
    cases hra : inCube R a with
    | true => exact Or.inr (h a hra)
    | false => exact Or.inl rfl

/-- **Testigo de fallo** (dirección «en coNP»): negar la contención es exhibir una
asignación de `Q(R)` que satisface `F`. -/
theorem not_cubeInU_iff {n : Nat} (F : CNF n) (R : Pat n) :
    ¬ cubeInU F R ↔ ∃ a : Assignment n, inCube R a = true ∧ falsifies F a = false := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hno
    apply h
    intro a ha
    cases hf : falsifies F a with
    | true => rfl
    | false => exact absurd ⟨a, ha, hf⟩ hno
  · rintro ⟨a, ha, hf⟩ hcu
    rw [hcu a ha] at hf
    exact Bool.noConfusion hf

theorem inCube_emptyPat {n : Nat} (a : Assignment n) : inCube (emptyPat n) a = true := by
  rw [inCube_eq_true]
  intro i b hb
  exact absurd hb (by simp [emptyPat])

/-- `G` es insatisfacible: ninguna asignación la satisface. -/
def Unsat {n : Nat} (G : CNF n) : Prop := ∀ a : Assignment n, falsifies G a = true

theorem unsat_iff {n : Nat} (G : CNF n) :
    Unsat G ↔ ¬ ∃ a : Assignment n, falsifies G a = false := by
  constructor
  · rintro h ⟨a, ha⟩
    rw [h a] at ha
    exact Bool.noConfusion ha
  · intro h a
    cases hf : falsifies G a with
    | true => rfl
    | false => exact absurd ⟨a, hf⟩ h

/-- **Ingrediente de dureza del Teo. 7.3**: con el cubo total `R = Q(all)`, la contención
`Q(R) ⊆ U(G)` *es* la insatisfacibilidad de `G`. -/
theorem containment_total_iff_unsat {n : Nat} (G : CNF n) :
    cubeInU G (emptyPat n) ↔ ¬ ∃ a : Assignment n, falsifies G a = false := by
  constructor
  · intro h
    rw [← unsat_iff]
    intro a
    exact h a (inCube_emptyPat a)
  · intro h a _
    rw [← unsat_iff] at h
    exact h a

/-! ## Cobertura y su descomposición -/

/-- Cobertura de la región prohibida: `U(F) ⊆ Cov(D)`. -/
def covCovers {n : Nat} (F : CNF n) (D : List (Pat n)) : Prop :=
  ∀ a : Assignment n, falsifies F a = true → cov n D a = true

/-- **Descomposición de la verificación** (Cor. 7.4 / Obs. 7.2): una familia es una DSOP
de `U(F)` sii es disjunta, cubre `U(F)` (una consulta) y cada uno de sus cubos está
contenido en `U(F)` (la parte por cubo). -/
theorem covers_iff_covCovers_and_contain {n : Nat} (F : CNF n) (D : List (Pat n)) :
    (∀ a : Assignment n, falsifies F a = true ↔ cov n D a = true)
      ↔ covCovers F D ∧ ∀ d ∈ D, cubeInU F d := by
  constructor
  · intro h
    refine ⟨fun a ha => (h a).mp ha, ?_⟩
    intro d hd a ha
    have hcov : cov n D a = true := (cov_eq_true_iff D a).mpr ⟨d, hd, ha⟩
    exact (h a).mpr hcov
  · rintro ⟨hcv, hcon⟩ a
    constructor
    · exact hcv a
    · intro hcov
      rw [cov_eq_true_iff] at hcov
      obtain ⟨d, hd, hda⟩ := hcov
      exact hcon d hd a hda

/-- **Testigo de fallo de la cobertura**: la consulta correcta es `¬F ∧ ¬Cov(D)`. -/
theorem covCovers_iff_witness {n : Nat} (F : CNF n) (D : List (Pat n)) :
    covCovers F D ↔ ¬ ∃ a : Assignment n, falsifies F a = true ∧ cov n D a = false := by
  constructor
  · rintro h ⟨a, hfa, hcov⟩
    rw [h a hfa] at hcov
    exact Bool.noConfusion hcov
  · intro h a hfa
    cases hc : cov n D a with
    | true => rfl
    | false => exact absurd ⟨a, hfa, hc⟩ h

/-- La consulta **equivocada** `F ∧ ¬Cov(D)` no refuta la cobertura: con `F = []` y
`D = []`, hay asignaciones que satisfacen `F` fuera de la cobertura y sin embargo `D`
cubre `U(F) = ∅`. -/
theorem wrong_query_refutes (n : Nat) :
    covCovers ([] : CNF n) [] ∧
      ∃ a : Assignment n, falsifies ([] : CNF n) a = false ∧ cov n [] a = false := by
  refine ⟨?_, fun _ => false, rfl, ?_⟩
  · intro a ha
    exact absurd ha (by simp [falsifies])
  · show cov n [] (fun _ => false) = false
    rfl

/-- Chequeo suficiente de contención por un solo cubo: `Q(R) ⊆ Q(d)` con `d ∈ D` da
`Q(R) ⊆ Cov(D)`. -/
theorem contained_of_cubeSubset {n : Nat} {D : List (Pat n)} {R d : Pat n}
    (hd : d ∈ D) (h : cubeSubset R d = true) :
    ∀ a : Assignment n, inCube R a = true → cov n D a = true := by
  intro a ha
  rw [cov_eq_true_iff]
  exact ⟨d, hd, cubeSubset_spec h a ha⟩

/-! ## El verificador de DSOP -/

/-- El chequeo `≤ 1` por punto implica `Nodup`: dos copias de un mismo patrón se ven en
`fill`. (Evita `DecidableEq`, que en el núcleo no existe para `Fin n → Bool`.) -/
theorem nodup_of_filter_le_one : (n : Nat) → (D : List (Pat n)) →
    (∀ a : Assignment n, (D.filter (fun d => inCube d a)).length ≤ 1) → D.Nodup
  | n, [], _ => List.nodup_nil
  | n, x :: t, h => by
      have hle : ∀ a : Assignment n, (t.filter (fun d => inCube d a)).length ≤ 1 :=
        fun a => Nat.le_trans (length_filter_le_cons (fun d : Pat n => inCube d a) x t) (h a)
      have ih := nodup_of_filter_le_one n t hle
      rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hxt
      have hfx : inCube x (fill x) = true := inCube_fill x
      have hpos : 0 < (t.filter (fun d => inCube d (fill x))).length := by
        apply length_pos_of_mem
        rw [List.mem_filter]
        exact ⟨hxt, hfx⟩
      have h1 := h (fill x)
      have h2 : (x :: t).filter (fun d => inCube d (fill x))
          = x :: t.filter (fun d => inCube d (fill x)) :=
        List.filter_cons_of_pos hfx
      rw [h2, List.length_cons] at h1
      exact absurd (Nat.lt_of_lt_of_le hpos (Nat.le_of_succ_le_succ h1)) (Nat.lt_irrefl 0)

/-- Verificador por enumeración: cobertura, contención por cubo y disjunción. La
condición `≤ 1` ya implica `Nodup` (`nodup_of_filter_le_one`). -/
def verifyDsop {n : Nat} (F : CNF n) (D : List (Pat n)) : Bool :=
  (allAssignments n).all (fun a => (falsifies F a) == (cov n D a))
    && D.all (fun d => cubeInUCheck F d)
    && (allAssignments n).all (fun a => decide ((D.filter (fun d => inCube d a)).length ≤ 1))

/-- **Sonoridad del verificador**: si `verifyDsop` acepta, `D` es una DSOP de `U(F)`. -/
theorem verifyDsop_sound {n : Nat} {F : CNF n} {D : List (Pat n)}
    (h : verifyDsop F D = true) : isDsop n D (falsifies F) := by
  unfold verifyDsop at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hcov, hcon⟩, hdisj⟩ := h
  have hcov' : ∀ a : Assignment n, falsifies F a = cov n D a := by
    intro a
    have h1 := (List.all_eq_true.mp hcov) a (mem_allAssignments n a)
    exact beq_iff_eq.mp h1
  have hcon' : ∀ d ∈ D, cubeInU F d := by
    intro d hd
    exact (cubeInUCheck_iff F d).mp ((List.all_eq_true.mp hcon) d hd)
  have hdisj' : ∀ a : Assignment n, (D.filter (fun d => inCube d a)).length ≤ 1 := by
    intro a
    exact of_decide_eq_true ((List.all_eq_true.mp hdisj) a (mem_allAssignments n a))
  have hnd' : D.Nodup := nodup_of_filter_le_one n D hdisj'
  refine ⟨?_, hnd', ?_⟩
  · intro a
    rw [hcov' a, cov_eq_true_iff]
  · exact pairDisj_of_disjFam ⟨hnd', hdisj'⟩

/-- **Completitud del verificador**: toda DSOP de `U(F)` es aceptada. -/
theorem verifyDsop_complete {n : Nat} {F : CNF n} {D : List (Pat n)}
    (h : isDsop n D (falsifies F)) : verifyDsop F D = true := by
  obtain ⟨hcov, hnd, hp⟩ := h
  have hdf : disjFam n D := disjFam_of_isDsop ⟨hcov, hnd, hp⟩
  have h2 : (allAssignments n).all (fun a => (falsifies F a) == (cov n D a)) = true := by
    apply List.all_eq_true.mpr
    intro a _
    apply beq_iff_eq.mpr
    cases hf : falsifies F a with
    | true =>
        have h : cov n D a = true := (cov_eq_true_iff D a).mpr ((hcov a).mp hf)
        rw [h]
    | false =>
        cases hc : cov n D a with
        | false => rfl
        | true =>
            exfalso
            rw [cov_eq_true_iff] at hc
            exact absurd ((hcov a).mpr hc) (by rw [hf]; exact Bool.noConfusion)
  have h3 : D.all (fun d => cubeInUCheck F d) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    rw [cubeInUCheck_iff]
    intro a hda
    exact (hcov a).mpr ⟨d, hd, hda⟩
  have h4 : (allAssignments n).all (fun a => decide ((D.filter (fun d => inCube d a)).length ≤ 1))
      = true := by
    apply List.all_eq_true.mpr
    intro a _
    exact decide_eq_true (hdf.2 a)
  unfold verifyDsop
  rw [h2, h3, h4]
  rfl

end Riveros.SAT
