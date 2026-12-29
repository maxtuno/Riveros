import Riveros.Circuit

/-!
# P14.4 (etapa 4b) — Marco composicional de circuitos

Para construir el circuito de una transición se añaden puertas una a una. Este módulo
da las reglas que permiten hacerlo conservando dos invariantes:

- `GateOK x gs`: en el vector `vars x gs`, la variable de la puerta `k` vale su función;
- `GateWFList x gs`: las referencias de la puerta `k` están antes de `|x| + k`.

Ambas se conservan al **añadir una puerta** (`gateSpec_neg`, `gateSpec_conj`,
`gateSpec_disj`, `gateSpec_const`). Además:

- `gateSpec_restrict`: quitar la última puerta conserva el invariante;
- `var_agree`: **si dos vectores tienen la misma longitud, coinciden en las entradas y
  ambos satisfacen las ecuaciones de las puertas, entonces `vars` coincide en todas las
  variables**. Es el lema de corrección que hace componible la construcción: sólo hay
  que verificar puerta a puerta.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## 1. Los dos invariantes -/

/-- La variable de cada puerta vale su función en el vector `vars x gs`. -/
def GateOK (x : Word) (gs : List Gate) : Prop :=
  ∀ k (hk : k < gs.length),
    (vars x gs).getD (x.length + k) false = (gs[k]'hk).eval (fun i => (vars x gs).getD i false)

/-- Las referencias de cada puerta están antes de ella. -/
def GateWFList (x : Word) (gs : List Gate) : Prop :=
  ∀ k (hk : k < gs.length), ∀ i, i ∈ (gs[k]'hk).refs → i < x.length + k

/-- Invariante conjunto. -/
def GateSpec (x : Word) (gs : List Gate) : Prop := GateOK x gs ∧ GateWFList x gs

theorem gateSpec_nil (x : Word) : GateSpec x [] :=
  ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-! ## 2. Lemas sobre `vars` al añadir la última puerta -/

theorem vars_append_single (v : Word) (gs : List Gate) (g : Gate) :
    vars v (gs ++ [g])
      = vars v gs ++ [g.eval (fun i => (vars v gs).getD i false)] := by
  rw [vars_append]
  rfl

/-- Las variables antiguas no cambian al añadir una puerta. -/
theorem getD_vars_append_single (v : Word) (gs : List Gate) (g : Gate) {i : Nat}
    (hi : i < v.length + gs.length) :
    (vars v (gs ++ [g])).getD i false = (vars v gs).getD i false := by
  have hlen : (vars v gs).length = v.length + gs.length := vars_length v gs
  rw [vars_append_single]
  exact getD_append_left _ _ (by omega)

/-- La variable nueva vale la evaluación de la puerta. -/
theorem getD_vars_append_single_new (v : Word) (gs : List Gate) (g : Gate) :
    (vars v (gs ++ [g])).getD (v.length + gs.length) false
      = g.eval (fun i => (vars v gs).getD i false) := by
  have hlen : (vars v gs).length = v.length + gs.length := vars_length v gs
  rw [vars_append_single, ← hlen]
  exact getD_append_singleton _ _

theorem last_gate_getElem (gs : List Gate) (g : Gate) {k : Nat}
    (hk : k < (gs ++ [g]).length) (he : k = gs.length) :
    (gs ++ [g])[k]'hk = g := by
  subst he
  have h1 : (gs ++ [g])[gs.length]? = some g := by
    rw [List.getElem?_append_right (Nat.le_refl gs.length)]
    rw [show gs.length - gs.length = 0 from by omega]
    rfl
  rw [List.getElem?_eq_getElem hk] at h1
  exact Option.some.inj h1

/-- Las puertas antiguas evalúan igual antes y después de añadir la última. -/
theorem eval_congr_snoc {x : Word} {gs : List Gate} {g : Gate} (hWF : GateWFList x gs)
    (k : Nat) (hk : k < gs.length) :
    (gs[k]'hk).eval (fun i => (vars x (gs ++ [g])).getD i false)
      = (gs[k]'hk).eval (fun i => (vars x gs).getD i false) := by
  apply Gate.eval_congr
  intro i hi
  have hlt := hWF k hk i hi
  exact getD_vars_append_single x gs g (by omega : i < x.length + gs.length)

/-- La puerta nueva evalúa igual (si sus referencias están dentro). -/
theorem eval_new_eq {x : Word} {gs : List Gate} {g : Gate}
    (hval : ∀ i, i ∈ g.refs → i < x.length + gs.length) :
    g.eval (fun i => (vars x (gs ++ [g])).getD i false)
      = g.eval (fun i => (vars x gs).getD i false) := by
  apply Gate.eval_congr
  intro i hi
  exact getD_vars_append_single x gs g (hval i hi)

/-! ## 3. Añadir una puerta conserva el invariante -/

theorem gateOK_extend {x : Word} {gs : List Gate} {g : Gate}
    (hOK : GateOK x gs) (hWF : GateWFList x gs)
    (hval : ∀ i, i ∈ g.refs → i < x.length + gs.length) :
    GateOK x (gs ++ [g]) := by
  intro k hk
  have hk' : k < gs.length + 1 := by
    rw [List.length_append, List.length_singleton] at hk; exact hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | heq
  · have hget : (gs ++ [g])[k]'hk = gs[k]'hlt := List.getElem_append_left hlt
    rw [hget]
    have h1 : (vars x (gs ++ [g])).getD (x.length + k) false
        = (vars x gs).getD (x.length + k) false :=
      getD_vars_append_single x gs g (by omega)
    rw [h1, eval_congr_snoc hWF k hlt]
    exact hOK k hlt
  · have hget : (gs ++ [g])[k]'hk = g := last_gate_getElem gs g hk heq
    rw [hget, heq, getD_vars_append_single_new, eval_new_eq hval]

theorem gateWFList_extend {x : Word} {gs : List Gate} {g : Gate}
    (hWF : GateWFList x gs)
    (hval : ∀ i, i ∈ g.refs → i < x.length + gs.length) :
    GateWFList x (gs ++ [g]) := by
  intro k hk i hi
  have hk' : k < gs.length + 1 := by
    rw [List.length_append, List.length_singleton] at hk; exact hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | heq
  · have hget : (gs ++ [g])[k]'hk = gs[k]'hlt := List.getElem_append_left hlt
    rw [hget] at hi
    exact hWF k hlt i hi
  · have hget : (gs ++ [g])[k]'hk = g := last_gate_getElem gs g hk heq
    rw [hget] at hi
    rw [heq]
    exact hval i hi

/-- Quitar la última puerta conserva el invariante. -/
theorem gateSpec_restrict {x : Word} {gs : List Gate} {g : Gate}
    (h : GateSpec x (gs ++ [g])) : GateSpec x gs := by
  have hwf : GateWFList x gs := by
    intro k hk i hi
    have hk' : k < (gs ++ [g]).length := by
      rw [List.length_append, List.length_singleton]; omega
    have hget : (gs ++ [g])[k]'hk' = gs[k]'hk := List.getElem_append_left hk
    exact h.2 k hk' i (by rw [hget]; exact hi)
  refine ⟨?_, hwf⟩
  intro k hk
  have hk' : k < (gs ++ [g]).length := by
    rw [List.length_append, List.length_singleton]; omega
  have hget : (gs ++ [g])[k]'hk' = gs[k]'hk := List.getElem_append_left hk
  have h1 := h.1 k hk'
  rw [hget] at h1
  rw [getD_vars_append_single x gs g (by omega : x.length + k < x.length + gs.length)] at h1
  rw [eval_congr_snoc hwf k hk] at h1
  exact h1

/-! ## 4. Las cuatro puertas -/

theorem gateSpec_neg {x : Word} {gs : List Gate} {a : Nat}
    (h : GateSpec x gs) (ha : a < x.length + gs.length) :
    GateSpec x (gs ++ [Gate.neg a]) :=
  ⟨gateOK_extend h.1 h.2 (by simp [Gate.refs]; exact ha),
    gateWFList_extend h.2 (by simp [Gate.refs]; exact ha)⟩

theorem gateSpec_conj {x : Word} {gs : List Gate} {a b : Nat}
    (h : GateSpec x gs) (ha : a < x.length + gs.length) (hb : b < x.length + gs.length) :
    GateSpec x (gs ++ [Gate.conj a b]) :=
  ⟨gateOK_extend h.1 h.2 (by simp [Gate.refs]; exact ⟨ha, hb⟩),
    gateWFList_extend h.2 (by simp [Gate.refs]; exact ⟨ha, hb⟩)⟩

theorem gateSpec_disj {x : Word} {gs : List Gate} {a b : Nat}
    (h : GateSpec x gs) (ha : a < x.length + gs.length) (hb : b < x.length + gs.length) :
    GateSpec x (gs ++ [Gate.disj a b]) :=
  ⟨gateOK_extend h.1 h.2 (by simp [Gate.refs]; exact ⟨ha, hb⟩),
    gateWFList_extend h.2 (by simp [Gate.refs]; exact ⟨ha, hb⟩)⟩

theorem gateSpec_const {x : Word} {gs : List Gate} (b : Bool) (h : GateSpec x gs) :
    GateSpec x (gs ++ [Gate.const b]) :=
  ⟨gateOK_extend h.1 h.2 (by simp [Gate.refs]),
    gateWFList_extend h.2 (by simp [Gate.refs])⟩

/-! ## 5. El valor de la última puerta -/

theorem gateOK_last {x : Word} {gs : List Gate} {g : Gate}
    (h : GateSpec x (gs ++ [g])) :
    (vars x (gs ++ [g])).getD (x.length + gs.length) false
      = g.eval (fun i => (vars x (gs ++ [g])).getD i false) := by
  have hk : gs.length < (gs ++ [g]).length := by
    rw [List.length_append, List.length_singleton]; omega
  have hget : (gs ++ [g])[gs.length]'hk = g :=
    last_gate_getElem gs g hk rfl
  have h1 := h.1 gs.length hk
  rwa [hget] at h1

/-! ## 6. Corrección reutilizable: las ecuaciones determinan el vector -/

/-- Inducción por la cola de una lista. -/
theorem snoc_induction {α : Type} {P : List α → Prop} (h0 : P [])
    (hstep : ∀ (l : List α) (a : α), P l → P (l ++ [a])) : ∀ l : List α, P l := by
  intro l
  have hrev : ∀ m : List α, P m.reverse := by
    intro m
    induction m with
    | nil => simpa [List.reverse_nil] using h0
    | cons a t ih =>
        rw [List.reverse_cons]
        exact hstep _ a ih
  rw [← List.reverse_reverse l]
  exact hrev l.reverse

/-- **Si dos vectores de la misma longitud coinciden en las entradas y ambos satisfacen
las ecuaciones de las puertas, `vars` coincide en todas las variables.** -/
theorem var_agree (x y : Word) (hlen : x.length = y.length)
    (hin : ∀ i, i < x.length → x.getD i false = y.getD i false) :
    ∀ gs : List Gate, GateSpec x gs → GateSpec y gs →
      ∀ k, k < x.length + gs.length → (vars x gs).getD k false = (vars y gs).getD k false := by
  let P : List Gate → Prop := fun gs => GateSpec x gs → GateSpec y gs →
      ∀ k, k < x.length + gs.length → (vars x gs).getD k false = (vars y gs).getD k false
  have h0 : P [] := by
    intro hx hy k hk
    have hk' : k < x.length := by simpa using hk
    exact hin k hk'
  have hstep : ∀ (l : List Gate) (g : Gate), P l → P (l ++ [g]) := by
    intro l g ih hx hy k hk
    have hxr := gateSpec_restrict hx
    have hyr := gateSpec_restrict hy
    by_cases hk' : k < x.length + l.length
    · rw [getD_vars_append_single x l g hk',
        getD_vars_append_single y l g (by omega)]
      exact ih hxr hyr k hk'
    · have hke : k = x.length + l.length := by
        have hkl : k < x.length + (l ++ [g]).length := hk
        rw [List.length_append, List.length_singleton] at hkl
        omega
      subst hke
      have hx' := gateOK_last hx
      have hy' : (vars y (l ++ [g])).getD (x.length + l.length) false
          = g.eval (fun i => (vars y (l ++ [g])).getD i false) := by
        have h := gateOK_last hy
        rwa [← hlen] at h
      rw [hx', hy']
      apply Gate.eval_congr
      intro i hi
      have hklen : l.length < (l ++ [g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      have hgeq : (l ++ [g])[l.length]'hklen = g := last_gate_getElem l g hklen rfl
      have hlt : i < x.length + l.length :=
        hx.2 l.length hklen i (by rw [hgeq]; exact hi)
      rw [getD_vars_append_single x l g (by omega),
        getD_vars_append_single y l g (by omega)]
      exact ih hxr hyr i hlt
  exact snoc_induction h0 hstep

end Riveros.Cx
