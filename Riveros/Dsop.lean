import Riveros.Witness

/-!
# P3.4 — COVERTRACE como compilador DSOP (Prop. 7.2, Teo. 7.3)

Fuente: O. Riveros, *COVERTRACE-SAT: compilación por subcubos disjuntos*, Parte I,
§7.1 (Def. 7.1, Prop. 7.2, Teo. 7.3) y §7.2 (consultas soportadas por una DSOP).

Un patrón `p` codifica el término `T(p) = ⋀_{i ∈ supp(p)} (x_i si p_i = 1, ¬x_i si
p_i = 0)`, que se satisface exactamente en `Q(p)`.

Contenido:

- `termSat`, `isDsop`: cobertura + no repetición + disjunción por pares.
- **`falsifies_eq_terms`** (Prop. 7.2): `¬F ≡ ⋁_{C ∈ F} T(p(C))`.
- **`trace_isDsop`** (Teo. 7.3): `trace n F` es una DSOP para `falsifies F`.
- **`isDsop_satCount`** (consulta CT): para una DSOP, `#g = volSum U`; en particular
  `#SAT(F) = 2^n − volSum (trace F)`.
- **`isDsop_entails_iff`** (consulta CE): `g ⊨ C` sii ningún cubo de `U` es compatible
  con `p(C)`; se decide en `O(|U|)` chequeos de compatibilidad.
- **`isDsop_slice`** (consulta CD): el rebanado de una DSOP es una DSOP de la función
  condicionada.
- **`trace_satisfiable_iff`** y **`trace_witness`** (consulta SAT): criterio de
  satisfacibilidad y testigo voraz.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Términos y DSOP -/

/-- Semántica de un término: `T(p)` se satisface exactamente en `Q(p)`. -/
abbrev termSat {n : Nat} (p : Pat n) (a : Assignment n) : Bool := inCube p a

/-- `U` es una DSOP (DNF determinista) para `g`: los términos cubren `g`, no hay
repeticiones y los cubos son disjuntos dos a dos. -/
def isDsop (n : Nat) (U : List (Pat n)) (g : Assignment n → Bool) : Prop :=
  (∀ a, g a = true ↔ ∃ d ∈ U, inCube d a = true)
    ∧ U.Nodup
    ∧ (∀ p ∈ U, ∀ q ∈ U, p ≠ q → ∀ a : Assignment n,
        ¬ (inCube p a = true ∧ inCube q a = true))

/-- Una DSOP es una familia disjunta (en el sentido de `disjFam`). -/
theorem disjFam_of_isDsop {n : Nat} {U : List (Pat n)} {g : Assignment n → Bool}
    (h : isDsop n U g) : disjFam n U := by
  refine ⟨h.2.1, ?_⟩
  intro a
  apply Classical.byContradiction
  intro hgt
  have h2 : 2 ≤ (U.filter (fun d => inCube d a)).length :=
    Nat.succ_le_of_lt (Nat.lt_of_not_le hgt)
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair_of_two_le _ (List.Pairwise.filter _ h.2.1) h2
  rw [List.mem_filter] at hp hq
  exact h.2.2 p hp.1 q hq.1 hpq a ⟨hp.2, hq.2⟩

/-! ## Prop. 7.2: los cubos prohibidos son los términos de `¬F` -/

/-- **Prop. 7.2**: `¬F ≡ ⋁_{C ∈ F} T(p(C))`, es decir `a` falsifica `F` sii satisface
algún término `T(p(C))`. -/
theorem falsifies_eq_terms (n : Nat) (F : CNF n) (a : Assignment n) :
    falsifies F a = true ↔ ∃ C ∈ F, inCube (clausePattern C) a = true := by
  rw [falsifies_eq_true]
  constructor
  · rintro ⟨C, hC, hfalse⟩
    exact ⟨C, hC, by rw [← clauseFalse_eq_inCube]; exact hfalse⟩
  · rintro ⟨C, hC, hterm⟩
    exact ⟨C, hC, by rw [clauseFalse_eq_inCube]; exact hterm⟩

/-- Versión como función booleana: `falsifies F a = F.any (fun C => inCube (p(C)) a)`. -/
theorem falsifies_eq_terms_fun (n : Nat) (F : CNF n) (a : Assignment n) :
    falsifies F a = F.any (fun C => inCube (clausePattern C) a) := by
  apply bool_eq_of_iff
  rw [List.any_eq_true]
  exact falsifies_eq_terms n F a

/-! ## Teo. 7.3: COVERTRACE compila `¬F` en una DSOP -/

/-- **Teo. 7.3**: la familia producida por COVERTRACE sobre `F` es una DSOP para
`falsifies F` (es decir, para `¬F`): los términos cubren `¬F` y son mutuamente
disjuntos. -/
theorem trace_isDsop (n : Nat) (F : CNF n) : isDsop n (trace n F) (falsifies F) := by
  refine ⟨?_, (disjFam_trace n F).1, ?_⟩
  · intro a
    rw [← cov_trace n F a, cov_eq_true_iff]
  · exact pairDisj_of_disjFam (disjFam_trace n F)

/-! ## Consulta CT: conteo exacto de modelos -/

/-- **CT**: para una DSOP, el número de modelos es el volumen total. -/
theorem isDsop_satCount {n : Nat} {U : List (Pat n)} {g : Assignment n → Bool}
    (h : isDsop n U g) : satCount n g = volSum n U := by
  have hfun : g = cov n U := by
    funext a
    apply bool_eq_of_iff
    rw [h.1 a, cov_eq_true_iff]
  rw [hfun]
  exact satCount_cov n U (disjFam_of_isDsop h)

/-- **CT para COVERTRACE**: `#Fals(F) = volSum (trace F)` y
`#SAT(F) = 2^n − volSum (trace F)`. -/
theorem trace_satCount (n : Nat) (F : CNF n) :
    satCount n (falsifies F) = volSum n (trace n F) :=
  isDsop_satCount (trace_isDsop n F)

theorem trace_model_count (n : Nat) (F : CNF n) :
    satCount n (fun a => !falsifies F a) = 2 ^ n - volSum n (trace n F) :=
  satCount_eq_sub_volSum n F

/-- **Consulta SAT**: `F` es satisfacible sii `volSum (trace F) < 2^n`. -/
theorem trace_satisfiable_iff (n : Nat) (F : CNF n) :
    (∃ a : Assignment n, falsifies F a = false) ↔ volSum n (trace n F) < 2 ^ n :=
  satisfiable_iff_volSum_lt n F

/-- **Consulta SAT (testigo)**: si `F` es satisfacible, el voraz extrae un modelo. -/
theorem trace_witness (n : Nat) (F : CNF n) (h : volSum n (trace n F) < 2 ^ n) :
    falsifies F (witness n (trace n F)) = false := by
  rw [← cov_trace n F (witness n (trace n F))]
  exact witness_not_cov_disj (disjFam_trace n F) h

/-! ## Consulta CE: implicación clausal -/

/-- **CE**: `g ⊨ C` (toda asignación que satisface `g` satisface la cláusula `C`) sii
ningún cubo de `U` es compatible con `p(C)`. Basta `|U|` chequeos de compatibilidad. -/
theorem isDsop_entails_iff {n : Nat} {U : List (Pat n)} {g : Assignment n → Bool}
    (h : isDsop n U g) (C : Clause n) :
    (∀ a : Assignment n, g a = true → clauseFalse C a = false)
      ↔ ∀ d ∈ U, compatible d (clausePattern C) = false := by
  constructor
  · intro hg d hd
    apply Classical.byContradiction
    intro hne
    have hc : compatible d (clausePattern C) = true := by
      cases hcc : compatible d (clausePattern C) with
      | true => rfl
      | false => exact absurd hcc hne
    rw [compatible_iff_exists] at hc
    obtain ⟨a, hda, hca⟩ := hc
    have hga : g a = true := (h.1 a).mpr ⟨d, hd, hda⟩
    have hfalse : clauseFalse C a = true := by
      rw [clauseFalse_eq_inCube]; exact hca
    rw [hg a hga] at hfalse
    exact Bool.noConfusion hfalse
  · intro hc a hga
    cases hcl : clauseFalse C a with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨d, hd, hda⟩ := (h.1 a).mp hga
        have hca : inCube (clausePattern C) a = true := by
          rw [← clauseFalse_eq_inCube]; exact hcl
        have hcomp : compatible d (clausePattern C) = true :=
          (compatible_iff_exists d (clausePattern C)).mpr ⟨a, hda, hca⟩
        rw [hc d hd] at hcomp
        exact Bool.noConfusion hcomp

/-! ## Consulta CD: condicionamiento -/

/-- Rebanado por la primera coordenada: restringe el patrón a `x_0 = b`. -/
def sliceAt {n : Nat} (b : Bool) (d : Pat (n + 1)) : Option (Pat n) :=
  match d 0 with
  | none => some (fun i => d i.succ)
  | some c => if c = b then some (fun i => d i.succ) else none

/-- El rebanado de un cubo: `inCube d (consAssign b a)` sii el rebanado contiene `a`. -/
theorem inCube_consAssign_slice {n : Nat} (d : Pat (n + 1)) (b : Bool)
    (a : Assignment n) :
    inCube d (consAssign b a) = true ↔
      ∃ s, sliceAt b d = some s ∧ inCube s a = true := by
  cases hd : d 0 with
  | none =>
      have hs : sliceAt b d = some (fun i => d i.succ) := by simp [sliceAt, hd]
      constructor
      · intro h
        refine ⟨fun i => d i.succ, hs, ?_⟩
        rw [inCube_eq_true] at h ⊢
        intro i c hci
        exact h i.succ c hci
      · rintro ⟨s, hs', hsa⟩
        rw [hs] at hs'
        have hseq : s = (fun i => d i.succ) := (Option.some.inj hs').symm
        subst hseq
        rw [inCube_eq_true] at hsa ⊢
        intro i c hci
        cases i using Fin.cases with
        | zero => rw [hd] at hci; cases hci
        | succ j => exact hsa j c hci
  | some c =>
      by_cases hcb : c = b
      · rw [hcb] at hd
        have hs : sliceAt b d = some (fun i => d i.succ) := by simp [sliceAt, hd]
        constructor
        · intro h
          refine ⟨fun i => d i.succ, hs, ?_⟩
          rw [inCube_eq_true] at h ⊢
          intro i cc hci
          exact h i.succ cc hci
        · rintro ⟨s, hs', hsa⟩
          rw [hs] at hs'
          have hseq : s = (fun i => d i.succ) := (Option.some.inj hs').symm
          subst hseq
          rw [inCube_eq_true] at hsa ⊢
          intro i cc hci
          cases i using Fin.cases with
          | zero =>
              rw [consAssign_zero]
              rw [hd] at hci
              exact Option.some.inj hci
          | succ j => exact hsa j cc hci
      · have hs : sliceAt b d = none := by simp [sliceAt, hd, hcb]
        constructor
        · intro h
          exfalso
          rw [inCube_eq_true] at h
          have h0 := h 0 c hd
          rw [consAssign_zero] at h0
          exact hcb h0.symm
        · rintro ⟨s, hs', _⟩
          rw [hs] at hs'
          cases hs'

/-- Rebanado de una familia. -/
def sliceFam (n : Nat) (b : Bool) (U : List (Pat (n + 1))) : List (Pat n) :=
  U.filterMap (sliceAt b)

theorem mem_sliceFam {n : Nat} (b : Bool) (U : List (Pat (n + 1))) (s : Pat n) :
    s ∈ sliceFam n b U ↔ ∃ d ∈ U, sliceAt b d = some s :=
  List.mem_filterMap

theorem cov_sliceFam {n : Nat} (b : Bool) (U : List (Pat (n + 1))) (a : Assignment n) :
    cov n (sliceFam n b U) a = cov (n + 1) U (consAssign b a) := by
  apply bool_eq_of_iff
  rw [cov_eq_true_iff, cov_eq_true_iff]
  constructor
  · rintro ⟨s, hs, hsa⟩
    obtain ⟨d, hd, hsd⟩ := (mem_sliceFam b U s).mp hs
    exact ⟨d, hd, (inCube_consAssign_slice d b a).mpr ⟨s, hsd, hsa⟩⟩
  · rintro ⟨d, hd, hda⟩
    obtain ⟨s, hsd, hsa⟩ := (inCube_consAssign_slice d b a).mp hda
    exact ⟨s, (mem_sliceFam b U s).mpr ⟨d, hd, hsd⟩, hsa⟩

/-- `Nodup` de un `filterMap` cuando la fibra de cada `some` tiene a lo sumo un elemento
de la lista. -/
theorem nodup_filterMap_some {α β : Type} (f : α → Option β) :
    (l : List α) → l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, ∀ s : β, f x = some s → f y = some s → x = y) →
      (l.filterMap f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: t, hnd, hinj => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hxt, hnd_t⟩ := hnd
      have ih := nodup_filterMap_some f t hnd_t
        (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      rw [List.filterMap_cons]
      cases hfx : f x with
      | none => exact ih
      | some s =>
          rw [List.nodup_cons]
          refine ⟨?_, ih⟩
          intro hmem
          rw [List.mem_filterMap] at hmem
          obtain ⟨y, hy, hfy⟩ := hmem
          have hxy : x = y := hinj x List.mem_cons_self y (List.mem_cons_of_mem _ hy) s hfx hfy
          exact hxt (hxy ▸ hy)

/-- **CD**: el rebanado de una DSOP es una DSOP de la función condicionada. -/
theorem isDsop_slice {n : Nat} {U : List (Pat (n + 1))}
    {g : Assignment (n + 1) → Bool} (h : isDsop (n + 1) U g) (b : Bool) :
    isDsop n (sliceFam n b U) (fun a => g (consAssign b a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    show g (consAssign b a) = true ↔ ∃ d ∈ sliceFam n b U, inCube d a = true
    constructor
    · intro hg
      obtain ⟨d, hd, hda⟩ := (h.1 (consAssign b a)).mp hg
      obtain ⟨s, hsd, hsa⟩ := (inCube_consAssign_slice d b a).mp hda
      exact ⟨s, (mem_sliceFam b U s).mpr ⟨d, hd, hsd⟩, hsa⟩
    · rintro ⟨s, hs, hsa⟩
      obtain ⟨d, hd, hsd⟩ := (mem_sliceFam b U s).mp hs
      have hda : inCube d (consAssign b a) = true :=
        (inCube_consAssign_slice d b a).mpr ⟨s, hsd, hsa⟩
      exact (h.1 (consAssign b a)).mpr ⟨d, hd, hda⟩
  · apply nodup_filterMap_some (sliceAt b) U h.2.1
    intro x hx y hy s hxs hys
    apply Classical.byContradiction
    intro hne
    -- un punto de `Q(s)` da un punto común de `Q(x)` y `Q(y)`
    have ha : inCube s (fill s) = true := inCube_fill s
    have hx' : inCube x (consAssign b (fill s)) = true :=
      (inCube_consAssign_slice x b (fill s)).mpr ⟨s, hxs, ha⟩
    have hy' : inCube y (consAssign b (fill s)) = true :=
      (inCube_consAssign_slice y b (fill s)).mpr ⟨s, hys, ha⟩
    exact h.2.2 x hx y hy hne (consAssign b (fill s)) ⟨hx', hy'⟩
  · intro p hp q hq hpq a ⟨hpa, hqa⟩
    obtain ⟨d, hd, hsd⟩ := (mem_sliceFam b U p).mp hp
    obtain ⟨e, he, hse⟩ := (mem_sliceFam b U q).mp hq
    have hde : d ≠ e := by
      intro hde
      rw [hde] at hsd
      rw [hsd] at hse
      exact hpq (Option.some.inj hse)
    exact h.2.2 d hd e he hde (consAssign b a)
      ⟨(inCube_consAssign_slice d b a).mpr ⟨p, hsd, hpa⟩,
       (inCube_consAssign_slice e b a).mpr ⟨q, hse, hqa⟩⟩

end Riveros.SAT
