import Riveros.CubeDiff

/-!
# P3.2 — `AddCube` y el invariante de COVERTRACE (Teo. 4.1)

Fuente: O. Riveros, *COVERTRACE-SAT: compilación por subcubos disjuntos*, Parte I,
§3.3 (Alg. 2 `AddCube`) y §4 (Teo. 4.1: invariante, disjunción y conteo exacto).

Convenciones: una *familia* es una lista `U : List (Fin n → Option Bool)` de patrones.
- `cov n U a` : `a` pertenece a algún cubo de `U` (`Cov(U)`).
- `volSum n U` : `Σ_{d ∈ U} 2^{freeCount d}` (volumen total).
- `disjFam n U` : la familia no tiene repeticiones y cada asignación está cubierta a lo
  sumo una vez.

Contenido:

- `cov_subFamily`, `cov_foldl_subFamily`, `cov_pieces`: tras restar `R` la unión es
  `Cov(P) ∩ ¬Q(R)`; tras restar toda `U` a `[q]` queda `Q(q) \ Cov(U)`.
- `disjFam_flatMap`, `disjFam_subFamily`, `disjFam_foldl_subFamily`, `disjFam_pieces`,
  `disjFam_addCube`: la disjunción se conserva.
- **`cov_addCube`**: `Cov(U ++ piezas) = Cov(U) ∪ Q(q)`.
- **`satCount_cov`** (aditividad del volumen): para una familia disjunta,
  `|Cov(U)| = volSum n U`.
- **`cov_trace`**, **`disjFam_trace`**, **`satCount_eq_sub_volSum`**:
  Teo. 4.1 — tras procesar la CNF `F`, la familia es disjunta, su unión es la región
  prohibida `U(F)` y `#SAT(F) = 2^n − Σ_{d ∈ U} 2^{freeCount d}`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Cobertura, volumen y disjunción -/

/-- `a` está cubierto por la familia `U` (`Cov(U)`). -/
def cov (n : Nat) (U : List (Fin n → Option Bool)) (a : Assignment n) : Bool :=
  U.any (fun d => inCube d a)

/-- Volumen total: `Σ_{d ∈ U} 2^{freeCount d}`. -/
def volSum (n : Nat) (U : List (Fin n → Option Bool)) : Nat :=
  (U.map (fun d => 2 ^ freeCount n d)).sum

/-- La familia es disjunta: sin repeticiones y cada asignación cubierta a lo sumo una
vez. -/
def disjFam (n : Nat) (U : List (Fin n → Option Bool)) : Prop :=
  U.Nodup ∧ ∀ a : Assignment n, (U.filter (fun d => inCube d a)).length ≤ 1

theorem cov_eq_true_iff {n : Nat} (U : List (Fin n → Option Bool)) (a : Assignment n) :
    cov n U a = true ↔ ∃ d ∈ U, inCube d a = true := by
  rw [cov, List.any_eq_true]

theorem cov_nil (n : Nat) (a : Assignment n) : cov n [] a = false := rfl

theorem cov_cons (n : Nat) (d : Fin n → Option Bool) (U : List (Fin n → Option Bool))
    (a : Assignment n) : cov n (d :: U) a = (inCube d a || cov n U a) := by
  show (d :: U).any (fun e => inCube e a) = _
  rw [List.any_cons]
  rfl

theorem cov_append (n : Nat) (U V : List (Fin n → Option Bool)) (a : Assignment n) :
    cov n (U ++ V) a = (cov n U a || cov n V a) := by
  rw [cov, List.any_append]; rfl

theorem volSum_nil (n : Nat) : volSum n [] = 0 := rfl

theorem volSum_cons (n : Nat) (d : Fin n → Option Bool) (U : List (Fin n → Option Bool)) :
    volSum n (d :: U) = 2 ^ freeCount n d + volSum n U := by
  simp [volSum]

theorem volSum_append (n : Nat) (U V : List (Fin n → Option Bool)) :
    volSum n (U ++ V) = volSum n U + volSum n V := by
  rw [volSum, volSum, volSum, List.map_append, List.sum_append]

/-! ## Lemas de conteo sobre listas -/

/-- Un miembro de una lista da longitud positiva. -/
theorem length_pos_of_mem {α : Type} {l : List α} {x : α} (h : x ∈ l) : 0 < l.length :=
  List.length_pos_iff_exists_mem.mpr ⟨x, h⟩

/-- Dos miembros distintos fuerzan longitud al menos 2. -/
theorem two_le_length_of_mem_ne {α : Type} : (l : List α) → {x y : α} →
    x ∈ l → y ∈ l → x ≠ y → 2 ≤ l.length
  | [], _, _, hx, _, _ => by cases hx
  | z :: t, x, y, hx, hy, hne => by
      rw [List.mem_cons] at hx hy
      rcases hx with hxz | hx
      · subst hxz
        rcases hy with hyz | hy
        · subst hyz; exact absurd rfl hne
        · have := length_pos_of_mem hy
          show 2 ≤ t.length + 1
          omega
      · rcases hy with hyz | hy
        · subst hyz
          have := length_pos_of_mem hx
          show 2 ≤ t.length + 1
          omega
        · have := two_le_length_of_mem_ne t hx hy hne
          show 2 ≤ t.length + 1
          omega

/-- En una lista sin repeticiones, longitud ≥ 2 da dos miembros distintos. -/
theorem exists_pair_of_two_le {α : Type} : (l : List α) → l.Nodup → 2 ≤ l.length →
    ∃ x ∈ l, ∃ y ∈ l, x ≠ y
  | [], _, h => by simp at h
  | [x], _, h => by simp at h
  | x :: y :: t, h, _ => by
      rw [List.nodup_cons] at h
      exact ⟨x, by simp, y, by simp, fun hxy => h.1 (hxy ▸ by simp)⟩

/-- Si todos los términos de una lista de naturales son `≤ 1`, la suma es el número de
unos. -/
theorem sum_eq_length_filter_one : (l : List Nat) → (∀ x ∈ l, x ≤ 1) →
    l.sum = (l.filter (fun x => decide (x = 1))).length
  | [], _ => rfl
  | x :: t, h => by
      have hx : x ≤ 1 := h x (by simp)
      have ht : ∀ y ∈ t, y ≤ 1 := fun y hy => h y (by simp [hy])
      have ih := sum_eq_length_filter_one t ht
      rw [List.sum_cons, ih]
      have hx01 : x = 0 ∨ x = 1 := by omega
      rcases hx01 with hx0 | hx1
      · subst hx0
        have hf : (List.filter (fun y => decide (y = 1)) (0 :: t))
            = List.filter (fun y => decide (y = 1)) t :=
          List.filter_cons_of_neg (by simp)
        rw [hf, Nat.zero_add]
      · subst hx1
        have hf : (List.filter (fun y => decide (y = 1)) (1 :: t))
            = 1 :: List.filter (fun y => decide (y = 1)) t :=
          List.filter_cons_of_pos (by simp)
        rw [hf, List.length_cons]
        omega

/-- El cardinal filtrado de un `flatMap` es la suma de los cardinales filtrados. -/
theorem length_filter_flatMap {α β : Type} (f : α → List β) (P : List α) (c : β → Bool) :
    ((P.flatMap f).filter c).length = (P.map (fun p => ((f p).filter c).length)).sum := by
  rw [List.filter_flatMap, List.length_flatMap]

/-- Un filtro no vacío testifica su predicado. -/
theorem exists_mem_of_filter_pos {α : Type} {l : List α} {c : α → Bool}
    (h : 0 < (l.filter c).length) : ∃ d ∈ l, c d = true := by
  obtain ⟨d, hd⟩ := List.length_pos_iff_exists_mem.mp h
  rw [List.mem_filter] at hd
  exact ⟨d, hd.1, hd.2⟩

/-! ## Disjunción: consecuencias y operaciones -/

theorem disjFam_nil (n : Nat) : disjFam n [] :=
  ⟨List.nodup_nil, fun a => by simp⟩

theorem disjFam_single (n : Nat) (q : Fin n → Option Bool) : disjFam n [q] := by
  refine ⟨by simp, ?_⟩
  intro a
  show ([q].filter (fun d => inCube d a)).length ≤ 1
  cases hq : inCube q a
  · rw [List.filter_cons_of_neg (by simp [hq])]
    simp
  · rw [List.filter_cons_of_pos (by simp [hq])]
    simp

/-- De la disjunción se sigue la disjunción por pares de patrones distintos. -/
theorem pairDisj_of_disjFam {n : Nat} {U : List (Fin n → Option Bool)}
    (h : disjFam n U) :
    ∀ p ∈ U, ∀ q ∈ U, p ≠ q → ∀ a : Assignment n,
      ¬ (inCube p a = true ∧ inCube q a = true) := by
  intro p hp q hq hne a ⟨hpa, hqa⟩
  have h1 : p ∈ U.filter (fun d => inCube d a) := List.mem_filter.mpr ⟨hp, hpa⟩
  have h2 : q ∈ U.filter (fun d => inCube d a) := List.mem_filter.mpr ⟨hq, hqa⟩
  have h3 := two_le_length_of_mem_ne _ h1 h2 hne
  have h4 := h.2 a
  omega

/-- Disjunción de dos familias con cubos mutuamente disjuntos. -/
theorem disjFam_append {n : Nat} {U V : List (Fin n → Option Bool)}
    (hU : disjFam n U) (hV : disjFam n V)
    (hout : ∀ a : Assignment n, cov n U a = true → cov n V a = true → False) :
    disjFam n (U ++ V) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hU.1, hV.1, ?_⟩
    intro x hx y hy hxy
    have hxa : inCube x (fill x) = true := inCube_fill x
    have hya : inCube y (fill x) = true := by rw [← hxy]; exact hxa
    have h1 : cov n U (fill x) = true := cov_eq_true_iff U (fill x) |>.mpr ⟨x, hx, hxa⟩
    have h2 : cov n V (fill x) = true := cov_eq_true_iff V (fill x) |>.mpr ⟨y, hy, hya⟩
    exact hout (fill x) h1 h2
  · intro a
    rw [List.filter_append, List.length_append]
    by_cases hUa : (U.filter (fun d => inCube d a)).length = 0
    · rw [hUa, Nat.zero_add]
      exact hV.2 a
    · have hpos : 0 < (U.filter (fun d => inCube d a)).length := by omega
      obtain ⟨d, hd, hda⟩ := exists_mem_of_filter_pos hpos
      have hcovU : cov n U a = true :=
        (cov_eq_true_iff U a).mpr ⟨d, hd, hda⟩
      have hVzero : (V.filter (fun d => inCube d a)).length = 0 := by
        apply Classical.byContradiction
        intro hne
        have hposV : 0 < (V.filter (fun d => inCube d a)).length := by omega
        obtain ⟨e, he, hea⟩ := exists_mem_of_filter_pos hposV
        exact hout a hcovU ((cov_eq_true_iff V a).mpr ⟨e, he, hea⟩)
      rw [hVzero, Nat.add_zero]
      exact hU.2 a

/-! ## El `flatMap` de `CubeDiff`: cobertura, subcubo y disjunción -/

/-- Cobertura del `flatMap`: `Cov(⨆_p CubeDiff(p,R)) = Cov(P) \ Q(R)`. -/
theorem cov_flatMap_cubeDiff (n : Nat) (R : Fin n → Option Bool)
    (P : List (Fin n → Option Bool)) (a : Assignment n) :
    cov n (P.flatMap (fun p => cubeDiff n p R)) a = (cov n P a && !inCube R a) := by
  apply bool_eq_of_iff
  rw [Bool.and_eq_true]
  constructor
  · intro h
    rw [cov_eq_true_iff] at h
    obtain ⟨d, hd, hda⟩ := h
    rw [List.mem_flatMap] at hd
    obtain ⟨p, hp, hpd⟩ := hd
    have h1 := cubeDiff_subset_p n R p d hpd a hda
    have h2 := cubeDiff_not_in_r n R p d hpd a hda
    refine ⟨?_, ?_⟩
    · exact (cov_eq_true_iff P a).mpr ⟨p, hp, h1⟩
    · cases hr : inCube R a with
      | false => rfl
      | true => rw [hr] at h2; exact Bool.noConfusion h2
  · rintro ⟨hP, hR⟩
    rw [cov_eq_true_iff] at hP
    obtain ⟨p, hp, hpa⟩ := hP
    have hpre : (inCube p a && !inCube R a) = true := by
      rw [Bool.and_eq_true]
      exact ⟨hpa, hR⟩
    obtain ⟨d, hd, hda⟩ := (cubeDiff_covers_all n R p a).mp hpre
    rw [cov_eq_true_iff]
    exact ⟨d, List.mem_flatMap.mpr ⟨p, hp, hd⟩, hda⟩

/-- Estructura de lista: `Nodup` de un `flatMap` dadas piezas sin repeticiones y
disjuntas entre sí. -/
theorem nodup_flatMap_of {α β : Type} (f : α → List β) (P : List α)
    (hP : P.Nodup) (hf : ∀ p ∈ P, (f p).Nodup)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ d ∈ f p, ∀ e ∈ f q, d ≠ e) :
    (P.flatMap f).Nodup := by
  induction P with
  | nil => simp
  | cons p t ih =>
      rw [List.nodup_cons] at hP
      obtain ⟨hpt, hPt⟩ := hP
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hf p List.mem_cons_self, ?_, ?_⟩
      · exact ih hPt (fun x hx => hf x (List.mem_cons_of_mem _ hx))
          (fun x hx y hy hxy =>
            hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
      · intro d hd e he
        rw [List.mem_flatMap] at he
        obtain ⟨q, hq, heq⟩ := he
        exact hdisj p List.mem_cons_self q (List.mem_cons_of_mem _ hq)
          (fun hpq => hpt (hpq ▸ hq)) d hd e heq

/-- **Disjunción de un `flatMap`**: si `P` es disjunta, cada pieza de `f p` es un
subcubo de `p`, y cada `f p` es disjunta, entonces `P.flatMap f` es disjunta. -/
theorem disjFam_flatMap {n : Nat} (f : (Fin n → Option Bool) → List (Fin n → Option Bool))
    (P : List (Fin n → Option Bool))
    (hP : disjFam n P)
    (hsub : ∀ p ∈ P, ∀ d ∈ f p, ∀ a : Assignment n, inCube d a = true → inCube p a = true)
    (hf : ∀ p ∈ P, disjFam n (f p)) :
    disjFam n (P.flatMap f) := by
  refine ⟨?_, ?_⟩
  · apply nodup_flatMap_of f P hP.1 (fun p hp => (hf p hp).1)
    intro p hp q hq hpq d hd e he hde
    have ha : inCube d (fill d) = true := inCube_fill d
    have h1 : inCube p (fill d) = true := hsub p hp d hd (fill d) ha
    have h2 : inCube q (fill d) = true := by
      have he2 : inCube e (fill d) = true := by
        rw [← hde]
        exact ha
      exact hsub q hq e he (fill d) he2
    exact pairDisj_of_disjFam hP p hp q hq hpq (fill d) ⟨h1, h2⟩
  · intro a
    rw [length_filter_flatMap]
    have hterms : ∀ p ∈ P, ((f p).filter (fun d => inCube d a)).length ≤ 1 :=
      fun p hp => (hf p hp).2 a
    have hsum := sum_eq_length_filter_one
      (P.map (fun p => ((f p).filter (fun d => inCube d a)).length))
      (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        exact hterms p hp)
    rw [hsum]
    -- el número de piezas con filtro de longitud 1 es a lo sumo 1
    have hfilter_eq : (P.map (fun p => ((f p).filter (fun d => inCube d a)).length)).filter
          (fun x => decide (x = 1))
        = (P.filter (fun p => ((f p).filter (fun d => inCube d a)).length = 1)).map
            (fun p => ((f p).filter (fun d => inCube d a)).length) := by
      rw [List.filter_map]
      rfl
    rw [hfilter_eq, List.length_map]
    apply Classical.byContradiction
    intro hgt
    have h2 : 2 ≤ (P.filter
        (fun p => ((f p).filter (fun d => inCube d a)).length = 1)).length :=
      Nat.succ_le_of_lt (Nat.lt_of_not_le hgt)
    have hnod : (P.filter (fun p => ((f p).filter (fun d => inCube d a)).length = 1)).Nodup :=
      List.Pairwise.filter _ hP.1
    obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair_of_two_le _ hnod h2
    rw [List.mem_filter] at hp hq
    have hp1 : ((f p).filter (fun d => inCube d a)).length = 1 := of_decide_eq_true hp.2
    have hq1 : ((f q).filter (fun d => inCube d a)).length = 1 := of_decide_eq_true hq.2
    have h1p : 0 < ((f p).filter (fun d => inCube d a)).length := by omega
    have h1q : 0 < ((f q).filter (fun d => inCube d a)).length := by omega
    obtain ⟨d, hd, hda⟩ := exists_mem_of_filter_pos h1p
    obtain ⟨e, he, hea⟩ := exists_mem_of_filter_pos h1q
    have hcp : inCube p a = true := hsub p hp.1 d hd a hda
    have hcq : inCube q a = true := hsub q hq.1 e he a hea
    have := pairDisj_of_disjFam hP p hp.1 q hq.1 hpq a ⟨hcp, hcq⟩
    exact this

/-! ## `subFamily`: sustraer un cubo a una familia -/

/-- Sustrae el cubo `Q(R)` a cada pieza de la familia `P` (cuerpo del bucle de Alg. 2). -/
def subFamily (n : Nat) (R : Fin n → Option Bool) (P : List (Fin n → Option Bool)) :
    List (Fin n → Option Bool) :=
  P.flatMap (fun p => cubeDiff n p R)

theorem cov_subFamily (n : Nat) (R : Fin n → Option Bool)
    (P : List (Fin n → Option Bool)) (a : Assignment n) :
    cov n (subFamily n R P) a = (cov n P a && !inCube R a) :=
  cov_flatMap_cubeDiff n R P a

/-- Las piezas de un `CubeDiff` forman una familia disjunta. -/
theorem disjFam_cubeDiff (n : Nat) (R p : Fin n → Option Bool) :
    disjFam n (cubeDiff n p R) := by
  refine ⟨cubeDiff_nodup n R p, ?_⟩
  intro a
  apply Classical.byContradiction
  intro hgt
  have h2 : 2 ≤ ((cubeDiff n p R).filter (fun d => inCube d a)).length :=
    Nat.succ_le_of_lt (Nat.lt_of_not_le hgt)
  have hnod : ((cubeDiff n p R).filter (fun d => inCube d a)).Nodup :=
    List.Pairwise.filter _ (cubeDiff_nodup n R p)
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair_of_two_le _ hnod h2
  rw [List.mem_filter] at hx hy
  exact cubeDiff_pairwise_disjoint n R p x hx.1 y hy.1 hxy a ⟨hx.2, hy.2⟩

/-- La disjunción se conserva al sustraer un cubo. -/
theorem disjFam_subFamily (n : Nat) (R : Fin n → Option Bool)
    (P : List (Fin n → Option Bool)) (hP : disjFam n P) :
    disjFam n (subFamily n R P) := by
  apply disjFam_flatMap _ P hP
  · intro p hp d hd a hda
    exact cubeDiff_subset_p n R p d hd a hda
  · intro p hp
    exact disjFam_cubeDiff n R p

/-! ## El bucle de `AddCube` -/

/-- El bucle de Alg. 2: sustrae cada cubo de `U` a la familia de piezas `P`. -/
def subtractAll (n : Nat) (U : List (Fin n → Option Bool)) (P : List (Fin n → Option Bool)) :
    List (Fin n → Option Bool) :=
  U.foldl (fun acc R => subFamily n R acc) P

/-- Las piezas nuevas que `AddCube` añade para el cubo `Q(q)` (el `P` de Alg. 2). -/
def pieces (n : Nat) (U : List (Fin n → Option Bool)) (q : Fin n → Option Bool) :
    List (Fin n → Option Bool) :=
  subtractAll n U [q]

/-- **Alg. 2 `AddCube`**: añade el cubo `Q(q)` a la familia disjunta `U`. -/
def addCube (n : Nat) (U : List (Fin n → Option Bool)) (q : Fin n → Option Bool) :
    List (Fin n → Option Bool) :=
  U ++ pieces n U q

theorem cov_foldl_subFamily (n : Nat) (U : List (Fin n → Option Bool)) :
    ∀ (P : List (Fin n → Option Bool)) (a : Assignment n),
      cov n (U.foldl (fun acc R => subFamily n R acc) P) a
        = (cov n P a && !cov n U a) := by
  induction U with
  | nil =>
      intro P a
      simp [cov]
  | cons R Us ih =>
      intro P a
      show cov n (Us.foldl (fun acc R => subFamily n R acc) (subFamily n R P)) a = _
      rw [ih (subFamily n R P) a, cov_subFamily]
      rw [cov_cons n R Us a, Bool.not_or, Bool.and_assoc]

/-- **Cobertura de las piezas**: `Cov(P) = Q(q) \ Cov(U)`. -/
theorem cov_pieces (n : Nat) (U : List (Fin n → Option Bool)) (q : Fin n → Option Bool)
    (a : Assignment n) :
    cov n (pieces n U q) a = (inCube q a && !cov n U a) := by
  rw [pieces, subtractAll, cov_foldl_subFamily]
  rw [cov_cons n q [] a, cov_nil]
  simp

theorem disjFam_foldl_subFamily (n : Nat) (U : List (Fin n → Option Bool)) :
    ∀ P : List (Fin n → Option Bool), disjFam n P →
      disjFam n (U.foldl (fun acc R => subFamily n R acc) P) := by
  induction U with
  | nil => intro P hP; exact hP
  | cons R Us ih =>
      intro P hP
      show disjFam n (Us.foldl (fun acc R => subFamily n R acc) (subFamily n R P))
      exact ih (subFamily n R P) (disjFam_subFamily n R P hP)

theorem disjFam_pieces (n : Nat) (U : List (Fin n → Option Bool)) (q : Fin n → Option Bool) :
    disjFam n (pieces n U q) :=
  disjFam_foldl_subFamily n U [q] (disjFam_single n q)

/-- **`Cov` de `AddCube`**: `Cov(U ∪ P) = Cov(U) ∪ Q(q)` (invariante de Teo. 4.1). -/
theorem cov_addCube (n : Nat) (U : List (Fin n → Option Bool)) (q : Fin n → Option Bool)
    (a : Assignment n) :
    cov n (addCube n U q) a = (cov n U a || inCube q a) := by
  rw [addCube, cov_append, cov_pieces]
  cases hx : cov n U a <;> cases hy : inCube q a <;> simp

/-- `AddCube` preserva la disjunción. -/
theorem disjFam_addCube (n : Nat) (U : List (Fin n → Option Bool)) (q : Fin n → Option Bool)
    (hU : disjFam n U) : disjFam n (addCube n U q) := by
  rw [addCube]
  apply disjFam_append hU (disjFam_pieces n U q)
  intro a h1 h2
  rw [cov_pieces] at h2
  have h3 : cov n U a = false := by
    cases h : cov n U a with
    | false => rfl
    | true => rw [h] at h2; simp at h2
  rw [h1] at h3
  exact Bool.noConfusion h3

/-! ## COVERTRACE sobre una CNF: el invariante (Teo. 4.1) -/

/-- Paso de COVERTRACE: procesar una cláusula. -/
def stepFam (n : Nat) (U : List (Fin n → Option Bool)) (C : Clause n) :
    List (Fin n → Option Bool) :=
  addCube n U (clausePattern C)

/-- Familia que produce COVERTRACE sobre la CNF `F` (Alg. 3). -/
def trace (n : Nat) (F : CNF n) : List (Fin n → Option Bool) :=
  F.foldl (stepFam n) []

theorem cov_foldl_stepFam (n : Nat) (F : CNF n) :
    ∀ (U₀ : List (Fin n → Option Bool)) (a : Assignment n),
      cov n (F.foldl (stepFam n) U₀) a = (cov n U₀ a || falsifies F a) := by
  induction F with
  | nil =>
      intro U₀ a
      show cov n U₀ a = (cov n U₀ a || false)
      simp
  | cons C T ih =>
      intro U₀ a
      show cov n (T.foldl (stepFam n) (stepFam n U₀ C)) a = _
      rw [ih (stepFam n U₀ C) a, stepFam, cov_addCube]
      have hf : falsifies (C :: T) a = (clauseFalse C a || falsifies T a) := by
        show (C :: T).any (fun C => clauseFalse C a) = _
        rw [List.any_cons]
        rfl
      rw [hf, ← clauseFalse_eq_inCube]
      exact Bool.or_assoc _ _ _

/-- **Teo. 4.1 (región prohibida)**: tras procesar `F`, la unión de los cubos es
exactamente `U(F)` (las asignaciones que falsifican `F`). -/
theorem cov_trace (n : Nat) (F : CNF n) (a : Assignment n) :
    cov n (trace n F) a = falsifies F a := by
  have h := cov_foldl_stepFam n F [] a
  rw [cov_nil] at h
  simpa [trace] using h

theorem disjFam_foldl_stepFam (n : Nat) (F : CNF n) :
    ∀ U₀ : List (Fin n → Option Bool), disjFam n U₀ →
      disjFam n (F.foldl (stepFam n) U₀) := by
  induction F with
  | nil => intro U₀ h; exact h
  | cons C T ih =>
      intro U₀ hU
      exact ih (stepFam n U₀ C) (disjFam_addCube n U₀ (clausePattern C) hU)

/-- **Teo. 4.1 (disjunción)**: la familia de COVERTRACE es disjunta. -/
theorem disjFam_trace (n : Nat) (F : CNF n) : disjFam n (trace n F) :=
  disjFam_foldl_stepFam n F [] (disjFam_nil n)

/-! ## Aditividad del volumen y conteo exacto -/

/-- `satCount` de una disyunción disjunta es la suma de los `satCount`. -/
theorem length_filter_or {α : Type} (p q : α → Bool) :
    (l : List α) → (∀ a ∈ l, ¬ (p a = true ∧ q a = true)) →
      (l.filter (fun a => p a || q a)).length
        = (l.filter p).length + (l.filter q).length
  | [], _ => rfl
  | x :: t, h => by
      have hx := h x List.mem_cons_self
      have ht : ∀ a ∈ t, ¬ (p a = true ∧ q a = true) :=
        fun a ha => h a (List.mem_cons_of_mem _ ha)
      have ih := length_filter_or p q t ht
      cases hp : p x
      · cases hq : q x
        · have h1 : List.filter (fun a => p a || q a) (x :: t)
              = List.filter (fun a => p a || q a) t :=
            List.filter_cons_of_neg (by simp [hp, hq])
          have h2 : List.filter p (x :: t) = List.filter p t :=
            List.filter_cons_of_neg (by simp [hp])
          have h3 : List.filter q (x :: t) = List.filter q t :=
            List.filter_cons_of_neg (by simp [hq])
          rw [h1, h2, h3, ih]
        · have h1 : List.filter (fun a => p a || q a) (x :: t)
              = x :: List.filter (fun a => p a || q a) t :=
            List.filter_cons_of_pos (by simp [hp, hq])
          have h2 : List.filter p (x :: t) = List.filter p t :=
            List.filter_cons_of_neg (by simp [hp])
          have h3 : List.filter q (x :: t) = x :: List.filter q t :=
            List.filter_cons_of_pos (by simp [hq])
          rw [h1, h2, h3, List.length_cons, List.length_cons, ih]
          omega
      · have hqx : q x = false := by
          cases hq : q x with
          | false => rfl
          | true => exact absurd ⟨hp, hq⟩ hx
        have h1 : List.filter (fun a => p a || q a) (x :: t)
            = x :: List.filter (fun a => p a || q a) t :=
          List.filter_cons_of_pos (by simp [hp])
        have h2 : List.filter p (x :: t) = x :: List.filter p t :=
          List.filter_cons_of_pos (by simp [hp])
        have h3 : List.filter q (x :: t) = List.filter q t :=
          List.filter_cons_of_neg (by simp [hqx])
        rw [h1, h2, h3, List.length_cons, List.length_cons, ih]
        omega

theorem satCount_or_disjoint {n : Nat} (p q : Assignment n → Bool)
    (h : ∀ a, ¬ (p a = true ∧ q a = true)) :
    satCount n (fun a => p a || q a) = satCount n p + satCount n q :=
  length_filter_or p q (allAssignments n) (fun a _ => h a)

theorem disjFam_cons_tail {n : Nat} {d : Fin n → Option Bool}
    {t : List (Fin n → Option Bool)} (h : disjFam n (d :: t)) : disjFam n t := by
  obtain ⟨hnod, hle⟩ := h
  refine ⟨(List.nodup_cons.mp hnod).2, ?_⟩
  intro a
  have h1 := hle a
  cases ha : inCube d a with
  | true =>
      rw [List.filter_cons_of_pos (by simp [ha])] at h1
      rw [List.length_cons] at h1
      omega
  | false =>
      rw [List.filter_cons_of_neg (by simp [ha])] at h1
      exact h1

theorem disjFam_cons_cov {n : Nat} {d : Fin n → Option Bool}
    {t : List (Fin n → Option Bool)} (h : disjFam n (d :: t)) {a : Assignment n}
    (ha : inCube d a = true) : cov n t a = false := by
  cases hc : cov n t a with
  | false => rfl
  | true =>
      exfalso
      rw [cov_eq_true_iff] at hc
      obtain ⟨e, he, hea⟩ := hc
      have hle := h.2 a
      have hfilt : (d :: t).filter (fun x => inCube x a)
          = d :: t.filter (fun x => inCube x a) :=
        List.filter_cons_of_pos ha
      have hmem : e ∈ t.filter (fun x => inCube x a) :=
        List.mem_filter.mpr ⟨he, hea⟩
      have hpos : 1 ≤ (t.filter (fun x => inCube x a)).length :=
        Nat.succ_le_of_lt (length_pos_of_mem hmem)
      rw [hfilt, List.length_cons] at hle
      omega

/-- **Aditividad del volumen**: el cardinal de la unión disjunta de una familia
disjunta es la suma de los volúmenes `2^{freeCount}`. -/
theorem satCount_cov (n : Nat) :
    (U : List (Fin n → Option Bool)) → disjFam n U →
      satCount n (cov n U) = volSum n U
  | [], _ => by simp [cov, satCount, volSum]
  | d :: t, h => by
      have htail : disjFam n t := disjFam_cons_tail h
      have hdisj : ∀ a : Assignment n, ¬ (inCube d a = true ∧ cov n t a = true) := by
        intro a ⟨hda, hct⟩
        rw [disjFam_cons_cov h hda] at hct
        exact Bool.noConfusion hct
      have hstep : satCount n (cov n (d :: t))
          = satCount n (fun a => inCube d a || cov n t a) := rfl
      rw [hstep, satCount_or_disjoint _ _ hdisj, satCount_inCube n d, satCount_cov n t htail]
      rw [volSum_cons]

/-- `#` de las asignaciones no cubiertas por una familia disjunta: `2^n − volSum`. -/
theorem satCount_not_cov {n : Nat} {U : List (Fin n → Option Bool)} (h : disjFam n U) :
    satCount n (fun a => !cov n U a) = 2 ^ n - volSum n U := by
  have h1 := satCount_add_complement (n := n) (p := cov n U)
  have h2 := satCount_cov n U h
  omega

/-- **Teorema 4.1 (conteo exacto)**: `#SAT(F) = 2^n − |Cov(U)| = 2^n − Σ_{d ∈ U} vol(d)`. -/
theorem satCount_eq_sub_volSum (n : Nat) (F : CNF n) :
    satCount n (fun a => !falsifies F a) = 2 ^ n - volSum n (trace n F) := by
  have hfun : (fun a : Assignment n => !falsifies F a)
      = fun a => !cov n (trace n F) a := by
    funext a
    rw [cov_trace]
  rw [hfun]
  exact satCount_not_cov (disjFam_trace n F)

/-- Corolario: el peso de Hamming de la máscara es el volumen de la familia de
COVERTRACE. -/
theorem popcnt_mask_eq_volSum (n : Nat) (F : CNF n) :
    popcnt (mask n (falsifies F)) = volSum n (trace n F) := by
  rw [popcnt_mask, ← satCount_cov n (trace n F) (disjFam_trace n F)]
  congr 1
  funext a
  exact (cov_trace n F a).symm

end Riveros.SAT
