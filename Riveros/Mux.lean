import Riveros.Trans

/-!
# P14.4 (etapa 4b-2) — El mux unario: leer un bit a posición variable

Las operaciones de cinta leen `input.getD read`, `wit.getD wread`, etc.: un bit en una
posición que no es constante, sino que viene dada por un **campo unario** de la fila.
Como `read` va en unario, el selector «`read = j`» es una condición de dos bits
(`isUnary`), y el bit leído es

$$\bigvee_{j < m} \bigl(\mathrm{isUnary}\;off\;j \wedge x_{bo + j}\bigr)$$

pues exactamente un selector es verdadero.

## Estructura

- `gateOK_of_wfList`: **la buena formación por sí sola da las ecuaciones** (`vars_gate`);
  basta comprobar `GateWFList`, que es local.
- `gateWFList_append` / `block_val` / `getD_vars_append_blk`: pegar bloques.
- `selGates` (`2m-1` puertas) y **`selGates_val`**: el selector `j` queda en la variable
  `B + selIdx m j` y vale `isUnary off j x`.
- `termGates` (`m` puertas) y **`termGates_val`**: `sel_j ∧ x_{bo+j}`.
- `orChain`, `orChain_wf`, **`orChain_val`**: cadena de disyunciones (`disj` sucesivas).
- `any_and_of_unique`: lema del mux (selectores uno-calientes).
- `muxGates` (**`4m-1` puertas**) y **`muxGates_val`**: la salida (variable `B + 4m - 2`)
  vale `x.getD (bo + decUnaryAt m off x) false`, es decir el bit de la fila en la
  posición que indica el campo unario `off`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## 1. Buena formación y bloques -/

theorem gateOK_of_wfList (x : Word) (l : List Gate) (h : GateWFList x l) : GateOK x l :=
  fun k hk => vars_gate x l hk (h k hk)

theorem gateWFList_prefix (x : Word) {l₁ l₂ : List Gate} (h : GateWFList x (l₁ ++ l₂)) :
    GateWFList x l₁ := by
  intro k hk i hi
  have hk' : k < (l₁ ++ l₂).length := by
    simp only [List.length_append]; omega
  have hget : (l₁ ++ l₂)[k]'hk' = l₁[k]'hk := List.getElem_append_left hk
  exact h k hk' i (by rw [hget]; exact hi)

theorem gateWFList_append (x : Word) {l₁ l₂ : List Gate}
    (h1 : GateWFList x l₁)
    (h2 : ∀ k (hk : k < l₂.length), ∀ i, i ∈ (l₂[k]'hk).refs → i < x.length + l₁.length + k) :
    GateWFList x (l₁ ++ l₂) := by
  intro k hk i hi
  by_cases hlt : k < l₁.length
  · have hget : (l₁ ++ l₂)[k]'hk = l₁[k]'hlt := List.getElem_append_left hlt
    rw [hget] at hi
    exact h1 k hlt i hi
  · have hge : l₁.length ≤ k := by omega
    have hk' : k - l₁.length < l₂.length := by
      simp only [List.length_append] at hk
      omega
    have hget : (l₁ ++ l₂)[k]'hk = l₂[k - l₁.length]'hk' :=
      List.getElem_append_right hge
    rw [hget] at hi
    have := h2 (k - l₁.length) hk' i hi
    omega

/-- El valor de la `k`-ésima puerta de un bloque pegado a `gs`. -/
theorem block_val {x : Word} {gs blk : List Gate} (hwf : GateWFList x (gs ++ blk))
    {k : Nat} (hk : k < blk.length) :
    (vars x (gs ++ blk)).getD (x.length + gs.length + k) false
      = (blk[k]'hk).eval (fun i => (vars x (gs ++ blk)).getD i false) := by
  have hk' : gs.length + k < (gs ++ blk).length := by
    simp only [List.length_append]; omega
  have h := vars_gate x (gs ++ blk) hk' (hwf (gs.length + k) hk')
  have hget : (gs ++ blk)[gs.length + k]'hk' = blk[k]'hk := by
    rw [List.getElem_append_right (by omega : gs.length ≤ gs.length + k)]
    congr 1
    omega
  rw [hget] at h
  rw [Nat.add_assoc]
  exact h

/-- Los valores anteriores a un bloque no cambian. -/
theorem getD_vars_append_blk (x : Word) (gs blk : List Gate) {i : Nat}
    (hi : i < (vars x gs).length) :
    (vars x (gs ++ blk)).getD i false = (vars x gs).getD i false := by
  rw [vars_append]
  exact vars_stable _ blk i hi

/-- Un bit de la fila original leído a través de un bloque. -/
theorem getD_vars_to_x (x : Word) (gs : List Gate) {i : Nat} (hi : i < x.length) :
    (vars x gs).getD i false = x.getD i false :=
  vars_stable x gs i hi

/-! ## 2. Los selectores -/

theorem isUnary_zero (off : Nat) (v : Word) : isUnary off 0 v = !v.getD off false := by
  unfold isUnary
  simp

theorem isUnary_succ (off j : Nat) (v : Word) :
    isUnary off (j + 1) v = (!v.getD (off + (j + 1)) false && v.getD (off + j) false) := by
  unfold isUnary
  rw [decide_eq_false (by omega : ¬ (j + 1 = 0))]
  have h1 : off + (j + 1 - 1) = off + j := by omega
  rw [h1, Bool.false_or]

/-- Índice de bloque del selector `j`. -/
def selIdx (m j : Nat) : Nat := if j = 0 then 0 else m + (j - 1)

theorem selIdx_zero (m : Nat) : selIdx m 0 = 0 := rfl

theorem selIdx_succ (m j : Nat) : selIdx m (j + 1) = m + j := by
  unfold selIdx
  rw [ite_eq_right (by omega : ¬ (j + 1 = 0))]
  omega

theorem selIdx_lt (m j : Nat) (hj : j < m) : selIdx m j < 2 * m - 1 := by
  unfold selIdx
  by_cases h : j = 0
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

/-- Puertas de los selectores `isUnary off j` (`j < m`): `m` negaciones y `m-1`
conjunciones. -/
def selGates (B m off : Nat) : List Gate :=
  (List.range m).map (fun j => Gate.neg (off + j))
  ++ (List.range (m - 1)).map (fun j => Gate.conj (B + j + 1) (off + j))

theorem selGates_length (B m off : Nat) : (selGates B m off).length = 2 * m - 1 := by
  unfold selGates
  rw [List.length_append, List.length_map, List.length_map, List.length_range,
    List.length_range]
  omega

theorem selGates_getElem?_neg (B m off : Nat) {j : Nat} (hj : j < m) :
    (selGates B m off)[j]? = some (Gate.neg (off + j)) := by
  have h1 : j < ((List.range m).map (fun j => Gate.neg (off + j))).length := by
    simp only [List.length_map, List.length_range]; omega
  rw [show selGates B m off = (List.range m).map (fun j => Gate.neg (off + j))
      ++ (List.range (m - 1)).map (fun j => Gate.conj (B + j + 1) (off + j)) from rfl,
    List.getElem?_append_left h1]
  simp [List.getElem?_range hj]

theorem selGates_getElem?_conj (B m off : Nat) {j' : Nat} (hj' : j' < m - 1) :
    (selGates B m off)[m + j']? = some (Gate.conj (B + j' + 1) (off + j')) := by
  have hlen : (m + j') - m = j' := by omega
  rw [show selGates B m off = (List.range m).map (fun j => Gate.neg (off + j))
      ++ (List.range (m - 1)).map (fun j => Gate.conj (B + j + 1) (off + j)) from rfl,
    List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
  simp only [List.length_map, List.length_range, hlen]
  simp [List.getElem?_range hj']

theorem selGates_getElem_neg (B m off : Nat) {j : Nat} (hj : j < m)
    (h : j < (selGates B m off).length) :
    (selGates B m off)[j]'h = Gate.neg (off + j) := by
  have h1 := selGates_getElem?_neg B m off hj
  rw [List.getElem?_eq_getElem h] at h1
  exact Option.some.inj h1

theorem selGates_getElem_conj (B m off : Nat) {j' : Nat} (hj' : j' < m - 1)
    (h : m + j' < (selGates B m off).length) :
    (selGates B m off)[m + j']'h = Gate.conj (B + j' + 1) (off + j') := by
  have h1 := selGates_getElem?_conj B m off hj'
  rw [List.getElem?_eq_getElem h] at h1
  exact Option.some.inj h1

/-- Buena formación de los selectores. -/
theorem selGates_wf (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (m off B : Nat) (hB : B = x.length + gs.length) (hoff : off < B) :
    GateWFList x (gs ++ selGates B m off) := by
  refine gateWFList_append x hgs ?_
  intro k hk i hi
  by_cases hkm : k < m
  · have hget := selGates_getElem_neg B m off hkm hk
    rw [hget] at hi
    simp only [Gate.refs, List.mem_singleton] at hi
    subst hi
    omega
  · have hge : m ≤ k := by omega
    have hk2 : k - m < m - 1 := by
      have := hk
      rw [selGates_length] at this
      omega
    have hopt : (selGates B m off)[k]? = some (Gate.conj (B + (k - m) + 1) (off + (k - m))) := by
      have := selGates_getElem?_conj B m off hk2
      rwa [show m + (k - m) = k from by omega] at this
    rw [List.getElem?_eq_getElem hk] at hopt
    have hget := Option.some.inj hopt
    rw [hget] at hi
    simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · omega
    · omega

/-- Valor de las negaciones del bloque de selectores. -/
theorem selGates_neg_val (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (m off B : Nat) (hB : B = x.length + gs.length) (hoff : off < B)
    (hrm : off + m ≤ x.length) :
    ∀ j, j < m →
      (vars x (gs ++ selGates B m off)).getD (B + j) false = !x.getD (off + j) false := by
  intro j hj
  have hwf := selGates_wf x gs hgs m off B hB hoff
  have hk : j < (selGates B m off).length := by rw [selGates_length]; omega
  rw [show B + j = x.length + gs.length + j from by omega, block_val hwf hk,
    selGates_getElem_neg B m off hj hk]
  simp only [Gate.eval]
  rw [getD_vars_to_x x _ (by omega : off + j < x.length)]

/-- **Valor de los selectores**: `B + selIdx m j` vale `isUnary off j x`. -/
theorem selGates_val (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (m off B : Nat) (hB : B = x.length + gs.length) (hoff : off < B)
    (hrm : off + m ≤ x.length) :
    ∀ j, j < m →
      (vars x (gs ++ selGates B m off)).getD (B + selIdx m j) false = isUnary off j x := by
  intro j hj
  have hwf := selGates_wf x gs hgs m off B hB hoff
  have hneg := selGates_neg_val x gs hgs m off B hB hoff hrm
  by_cases hj0 : j = 0
  · subst hj0
    rw [selIdx_zero, isUnary_zero]
    exact hneg 0 hj
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hk : m + j' < (selGates B m off).length := by rw [selGates_length]; omega
    rw [selIdx_succ]
    rw [show B + (m + j') = x.length + gs.length + (m + j') from by omega, block_val hwf hk,
      selGates_getElem_conj B m off (by omega : j' < m - 1) hk]
    rw [isUnary_succ]
    simp only [Gate.eval]
    rw [show B + j' + 1 = B + (j' + 1) from by omega, hneg (j' + 1) (by omega)]
    rw [getD_vars_to_x x _ (by omega : off + j' < x.length)]

/-! ## 3. Los términos `sel_j ∧ x_{bo+j}` -/

/-- Puertas de los términos del mux. -/
def termGates (B m bo : Nat) : List Gate :=
  (List.range m).map (fun j => Gate.conj (B + selIdx m j) (bo + j))

theorem termGates_length (B m bo : Nat) : (termGates B m bo).length = m := by
  simp [termGates]

theorem termGates_getElem?_eq (B m bo : Nat) {j : Nat} (hj : j < m) :
    (termGates B m bo)[j]? = some (Gate.conj (B + selIdx m j) (bo + j)) := by
  rw [show termGates B m bo = (List.range m).map
      (fun j => Gate.conj (B + selIdx m j) (bo + j)) from rfl]
  simp [List.getElem?_range hj]

theorem termGates_getElem (B m bo : Nat) {j : Nat} (hj : j < m)
    (h : j < (termGates B m bo).length) :
    (termGates B m bo)[j]'h = Gate.conj (B + selIdx m j) (bo + j) := by
  have h1 := termGates_getElem?_eq B m bo hj
  rw [List.getElem?_eq_getElem h] at h1
  exact Option.some.inj h1

theorem termGates_wf (x : Word) (gs : List Gate) (m off bo B : Nat)
    (hB : B = x.length + gs.length) (hsel : GateWFList x (gs ++ selGates B m off))
    (_hrm : off + m ≤ x.length) (hbm : bo + m ≤ x.length) :
    GateWFList x (gs ++ selGates B m off ++ termGates B m bo) := by
  refine gateWFList_append x hsel ?_
  intro k hk i hi
  have hk' : k < m := by
    have := hk; rw [termGates_length] at this; exact this
  have hget := termGates_getElem B m bo hk' hk
  rw [hget] at hi
  simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [List.length_append, selGates_length]
  rcases hi with rfl | rfl
  · have := selIdx_lt m k hk'; omega
  · omega

/-- **Valor de los términos**: la variable `B + (2m-1) + j` vale `sel_j ∧ x_{bo+j}`. -/
theorem termGates_val (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (m off bo B : Nat) (hB : B = x.length + gs.length) (hoff : off < B)
    (hrm : off + m ≤ x.length) (hbm : bo + m ≤ x.length) :
    ∀ j, j < m →
      (vars x (gs ++ selGates B m off ++ termGates B m bo)).getD (B + (2 * m - 1) + j) false
        = (isUnary off j x && x.getD (bo + j) false) := by
  intro j hj
  have hsel := selGates_wf x gs hgs m off B hB hoff
  have hwf := termGates_wf x gs m off bo B hB hsel hrm hbm
  have hk : j < (termGates B m bo).length := by rw [termGates_length]; exact hj
  have hidx : B + (2 * m - 1) + j
      = x.length + (gs ++ selGates B m off).length + j := by
    rw [List.length_append, selGates_length]; omega
  rw [hidx, block_val hwf hk, termGates_getElem B m bo hj hk]
  show ((vars x (gs ++ selGates B m off ++ termGates B m bo)).getD (B + selIdx m j) false
      && (vars x (gs ++ selGates B m off ++ termGates B m bo)).getD (bo + j) false) = _
  have hlt1 : B + selIdx m j < (vars x (gs ++ selGates B m off)).length := by
    rw [vars_length, List.length_append, selGates_length]
    have hsel_lt := selIdx_lt m j hj
    omega
  rw [getD_vars_append_blk x (gs ++ selGates B m off) (termGates B m bo) hlt1]
  rw [selGates_val x gs hgs m off B hB hoff hrm j hj]
  rw [getD_vars_to_x x _ (by omega : bo + j < x.length)]
/-! ## 4. OR de una lista de variables -/

def orVars (v : Word) : List Nat → Bool
  | [] => false
  | a :: as => v.getD a false || orVars v as

theorem orVars_cons (v : Word) (a : Nat) (l : List Nat) :
    orVars v (a :: l) = (v.getD a false || orVars v l) := rfl

theorem orVars_append (v : Word) (l₁ l₂ : List Nat) :
    orVars v (l₁ ++ l₂) = (orVars v l₁ || orVars v l₂) := by
  induction l₁ with
  | nil => simp [orVars]
  | cons a t ih => simp only [List.cons_append, orVars, ih, Bool.or_assoc]

theorem orVars_map (v : Word) (f : Nat → Nat) :
    (l : List Nat) → orVars v (l.map f) = l.any (fun a => v.getD (f a) false)
  | [] => rfl
  | a :: t => by
      simp only [List.map_cons, orVars, List.any_cons, orVars_map v f t]

theorem orVars_vars_append (x : Word) (gs blk : List Gate) :
    (l : List Nat) → (∀ b ∈ l, b < (vars x gs).length) →
      orVars (vars x (gs ++ blk)) l = orVars (vars x gs) l
  | [], _ => rfl
  | a :: t, hl => by
      rw [orVars_cons, orVars_cons,
        getD_vars_append_blk x gs blk (hl a (by simp)),
        orVars_vars_append x gs blk t (fun b hb => hl b (by simp [hb]))]

/-! ## 5. El lema del mux -/

theorem any_eq_of_iff {α : Type} {l : List α} {p q : α → Bool}
    (h : l.any p = true ↔ l.any q = true) : l.any p = l.any q := by
  cases hp : l.any p <;> cases hq : l.any q <;> simp_all

theorem any_and_of_unique {m k : Nat} {f g : Nat → Bool} (hk : k < m)
    (hf : ∀ j, j < m → (f j = true ↔ j = k)) :
    (List.range m).any (fun j => f j && g j) = g k := by
  have key : (List.range m).any (fun j => f j && g j) = true ↔ g k = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨j, hj, h⟩
      rw [List.mem_range] at hj
      rw [Bool.and_eq_true] at h
      have hjk : j = k := (hf j hj).mp h.1
      subst hjk
      exact h.2
    · intro h
      refine ⟨k, List.mem_range.mpr hk, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨(hf k hk).mpr rfl, h⟩
  cases hg : g k with
  | true => exact key.mpr hg
  | false =>
      cases ha : (List.range m).any (fun j => f j && g j) with
      | false => rfl
      | true =>
          have h1 : g k = true := key.mp ha
          rw [hg] at h1
          exact Bool.noConfusion h1

/-! ## 6. La cadena de disyunciones -/

def orChain : Nat → Nat → List Nat → List Gate
  | _, _, [] => []
  | N, acc, v :: vs => Gate.disj acc v :: orChain (N + 1) N vs

theorem orChain_nil (N acc : Nat) : orChain N acc [] = [] := rfl

theorem orChain_cons (N acc v : Nat) (vs : List Nat) :
    orChain N acc (v :: vs) = Gate.disj acc v :: orChain (N + 1) N vs := rfl

theorem orChain_length : (vs : List Nat) → ∀ (N acc : Nat),
    (orChain N acc vs).length = vs.length
  | [], _, _ => rfl
  | v :: vs, N, acc => by
      rw [orChain_cons, List.length_cons, List.length_cons, orChain_length vs (N + 1) N]

theorem orChain_wf_head {x : Word} {gs : List Gate} (hgs : GateWFList x gs)
    {acc N v : Nat} (hN : N = x.length + gs.length) (hacc : acc < N) (hv : v < N) :
    GateWFList x (gs ++ [Gate.disj acc v]) := by
  refine gateWFList_append x hgs ?_
  intro k hk i hi
  have hk0 : k = 0 := by rw [List.length_singleton] at hk; omega
  have hget : ([Gate.disj acc v])[k]'hk = Gate.disj acc v := by
    have h : ([Gate.disj acc v])[k]? = some (Gate.disj acc v) := by
      rw [hk0]
      rfl
    rw [List.getElem?_eq_getElem hk] at h
    exact Option.some.inj h
  rw [hget] at hi
  simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> omega

/-- El valor de la puerta `disj acc v` pegada a `gs`. -/
theorem disj_head_val (x : Word) (gs : List Gate) (hgs : GateWFList x gs) (acc v N : Nat)
    (hN : N = x.length + gs.length) (hacc : acc < N) (hv : v < N) :
    (vars x (gs ++ [Gate.disj acc v])).getD N false
      = ((vars x gs).getD acc false || (vars x gs).getD v false) := by
  have hwf := orChain_wf_head (v := v) hgs hN hacc hv
  have hlen0 : 0 < ([Gate.disj acc v]).length := by simp
  have hb := block_val hwf hlen0
  rw [Nat.add_zero] at hb
  rw [show N = x.length + gs.length from hN, hb]
  have h0 : ([Gate.disj acc v])[0]'hlen0 = Gate.disj acc v := rfl
  refine (congrArg (fun gt => gt.eval
    (fun i => (vars x (gs ++ [Gate.disj acc v])).getD i false)) h0).trans ?_
  show ((vars x (gs ++ [Gate.disj acc v])).getD acc false
      || (vars x (gs ++ [Gate.disj acc v])).getD v false) = _
  rw [getD_vars_append_blk x gs _ (by rw [vars_length]; omega),
    getD_vars_append_blk x gs _ (by rw [vars_length]; omega)]

theorem orChain_wf (vs : List Nat) :
    ∀ (x : Word) (gs : List Gate), GateWFList x gs → ∀ (acc N : Nat),
      N = x.length + gs.length → acc < N → (∀ b ∈ vs, b < N) →
      GateWFList x (gs ++ orChain N acc vs) := by
  induction vs with
  | nil =>
      intro x gs hgs acc N hN _ _
      rw [orChain_nil, List.append_nil]
      exact hgs
  | cons v vs' ih =>
      intro x gs hgs acc N hN hacc hvs
      have h1 : GateWFList x (gs ++ [Gate.disj acc v]) :=
        orChain_wf_head hgs hN hacc (by have := hvs v (by simp); omega)
      have heq : gs ++ orChain N acc (v :: vs')
          = (gs ++ [Gate.disj acc v]) ++ orChain (N + 1) N vs' := by
        rw [orChain_cons, List.append_assoc]
        rfl
      rw [heq]
      exact ih x (gs ++ [Gate.disj acc v]) h1 N (N + 1)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by omega)
        (fun b hb => by have := hvs b (by simp [hb]); omega)

/-- **El valor de la cadena** (con `gs` cuantificado dentro). -/
theorem orChain_val (vs : List Nat) :
    ∀ (x : Word) (gs : List Gate), GateWFList x gs → ∀ (acc N : Nat),
      N = x.length + gs.length → acc < N → (∀ b ∈ vs, b < N) → vs ≠ [] →
      (vars x (gs ++ orChain N acc vs)).getD (x.length + gs.length + vs.length - 1) false
        = ((vars x gs).getD acc false || orVars (vars x gs) vs) := by
  induction vs with
  | nil => intro _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | cons v vs' ih =>
      intro x gs hgs acc N hN hacc hvs hne
      have hv : v < N := by have := hvs v (by simp); omega
      cases vs' with
      | nil =>
          have hidx : x.length + gs.length + (v :: ([] : List Nat)).length - 1 = N := by
            have h1 : (v :: ([] : List Nat)).length = 1 := by simp
            rw [h1]
            omega
          rw [hidx, orChain_cons, orChain_nil]
          rw [disj_head_val x gs hgs acc v N hN hacc hv]
          rw [orVars_cons, orVars]
          simp only [Bool.or_false]
      | cons w ws =>
          have heq : gs ++ orChain N acc (v :: w :: ws)
              = (gs ++ [Gate.disj acc v]) ++ orChain (N + 1) N (w :: ws) := by
            rw [orChain_cons, List.append_assoc]
            rfl
          have hidx : x.length + gs.length + (v :: w :: ws).length - 1
              = x.length + (gs ++ [Gate.disj acc v]).length + (w :: ws).length - 1 := by
            have h1 : (v :: w :: ws).length = (w :: ws).length + 1 := by simp
            have h2 : (gs ++ [Gate.disj acc v]).length = gs.length + 1 := by simp
            rw [h1, h2]
            omega
          rw [heq, hidx]
          have hIH := ih x (gs ++ [Gate.disj acc v])
            (orChain_wf_head hgs hN hacc hv) N (N + 1)
            (by simp only [List.length_append, List.length_singleton]; omega)
            (by omega)
            (fun b hb => by have := hvs b (by simp [hb]); omega) (by simp)
          rw [hIH]
          have hor : orVars (vars x (gs ++ [Gate.disj acc v])) (w :: ws)
              = orVars (vars x gs) (w :: ws) := by
            refine orVars_vars_append x gs [Gate.disj acc v] (w :: ws) ?_
            intro b hb
            have := hvs b (by simp [hb])
            rw [vars_length]
            omega
          rw [hor, disj_head_val x gs hgs acc v N hN hacc hv]
          rw [orVars_cons (vars x gs) v (w :: ws)]
          simp only [Bool.or_assoc]

/-! ## 7. Las variables de los términos y el mux completo -/

/-- Variables de los términos del mux: `B + (2m-1) + j` para `j < m`. -/
def termVars (B m : Nat) : List Nat := (List.range m).map (fun j => B + (2 * m - 1) + j)

theorem termVars_length (B m : Nat) : (termVars B m).length = m := by
  simp [termVars]

/-- Las puertas del mux: selectores, términos y cadena OR. La salida es la variable
`B + 4m - 2` (última de la cadena). -/
def muxGates (B m off bo : Nat) : List Gate :=
  selGates B m off ++ termGates B m bo
    ++ orChain (B + (3 * m - 1)) (B + (2 * m - 1)) (termVars B m)

theorem muxGates_length (B m off bo : Nat) (hm : 1 ≤ m) :
    (muxGates B m off bo).length = 4 * m - 1 := by
  unfold muxGates
  rw [List.length_append, List.length_append, selGates_length, termGates_length,
    orChain_length, termVars_length]
  omega

theorem muxGates_cat (B m off bo : Nat) :
    muxGates B m off bo
      = (selGates B m off ++ termGates B m bo)
        ++ orChain (B + (3 * m - 1)) (B + (2 * m - 1)) (termVars B m) := by
  rw [muxGates, List.append_assoc]

/-- **`muxGates` es bien formado**. -/
theorem muxGates_wf (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (m off bo B : Nat) (hB : B = x.length + gs.length) (hoff : off < B)
    (hrm : off + m ≤ x.length) (hbm : bo + m ≤ x.length) (hm : 1 ≤ m) :
    GateWFList x (gs ++ muxGates B m off bo) := by
  have h1 : GateWFList x (gs ++ selGates B m off) :=
    selGates_wf x gs hgs m off B hB hoff
  have h2 : GateWFList x (gs ++ selGates B m off ++ termGates B m bo) :=
    termGates_wf x gs m off bo B hB h1 hrm hbm
  have hlen : x.length + (gs ++ selGates B m off ++ termGates B m bo).length
      = B + (3 * m - 1) := by
    rw [List.length_append, List.length_append, selGates_length, termGates_length, hB]
    omega
  have h3 : GateWFList x ((gs ++ selGates B m off ++ termGates B m bo)
      ++ orChain (B + (3 * m - 1)) (B + (2 * m - 1)) (termVars B m)) := by
    refine orChain_wf (termVars B m) x (gs ++ selGates B m off ++ termGates B m bo) h2
      (B + (2 * m - 1)) (B + (3 * m - 1)) hlen.symm (by omega) ?_
    intro b hb
    unfold termVars at hb
    rw [List.mem_map] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [List.mem_range] at hj
    omega
  have hcat : gs ++ muxGates B m off bo
      = (gs ++ selGates B m off ++ termGates B m bo)
        ++ orChain (B + (3 * m - 1)) (B + (2 * m - 1)) (termVars B m) := by
    rw [muxGates_cat]
    simp only [List.append_assoc]
  rw [hcat]
  exact h3

/-! ## 8. El teorema del mux -/

/-- Igualdad de booleanos a partir de la equivalencia de «ser `true`». -/
theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Un término de la OR se puede absorber si ya está en el rango. -/
theorem or_any_absorb {m : Nat} (hm : 1 ≤ m) (f : Nat → Bool) :
    (f 0 || (List.range m).any f) = (List.range m).any f := by
  apply bool_eq_of_iff
  simp only [Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (h | ⟨j, hj, hf⟩)
    · exact ⟨0, List.mem_range.mpr hm, h⟩
    · exact ⟨j, hj, hf⟩
  · rintro ⟨j, hj, hf⟩
    exact Or.inr ⟨j, hj, hf⟩

/-- **El valor del mux**: la salida (variable `B + 4m - 2`) es el bit de la fila en la
posición que indica el campo unario `off`: `x.getD (bo + decUnaryAt m off x)`. -/
theorem muxGates_val (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (m off bo B : Nat) (hB : B = x.length + gs.length) (hoff : off < B)
    (hrm : off + m ≤ x.length) (hbm : bo + m ≤ x.length)
    (hpref : prefUnit m off x) (htop : topZero m off x) (hm : 1 ≤ m) :
    GateWFList x (gs ++ muxGates B m off bo)
    ∧ (vars x (gs ++ muxGates B m off bo)).getD (B + (4 * m - 2)) false
        = x.getD (bo + decUnaryAt m off x) false := by
  refine ⟨muxGates_wf x gs hgs m off bo B hB hoff hrm hbm hm, ?_⟩
  have h1 : GateWFList x (gs ++ selGates B m off) :=
    selGates_wf x gs hgs m off B hB hoff
  have h2 : GateWFList x (gs ++ selGates B m off ++ termGates B m bo) :=
    termGates_wf x gs m off bo B hB h1 hrm hbm
  have hlen : x.length + (gs ++ selGates B m off ++ termGates B m bo).length
      = B + (3 * m - 1) := by
    rw [List.length_append, List.length_append, selGates_length, termGates_length, hB]
    omega
  have hcat : gs ++ muxGates B m off bo
      = (gs ++ selGates B m off ++ termGates B m bo)
        ++ orChain (x.length + (gs ++ selGates B m off ++ termGates B m bo).length)
            (B + (2 * m - 1)) (termVars B m) := by
    rw [muxGates_cat, hlen]
    simp only [List.append_assoc]
  have hne : termVars B m ≠ [] := by
    intro h
    have hl := termVars_length B m
    rw [h] at hl
    simp at hl
    omega
  have hvs : ∀ b ∈ termVars B m,
      b < x.length + (gs ++ selGates B m off ++ termGates B m bo).length := by
    rw [hlen]
    intro b hb
    unfold termVars at hb
    rw [List.mem_map] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [List.mem_range] at hj
    omega
  have hacc : B + (2 * m - 1)
      < x.length + (gs ++ selGates B m off ++ termGates B m bo).length := by
    rw [hlen]; omega
  have hidx : B + (4 * m - 2)
      = x.length + (gs ++ selGates B m off ++ termGates B m bo).length
        + (termVars B m).length - 1 := by
    rw [hlen, termVars_length]; omega
  rw [hcat, hidx]
  rw [orChain_val (termVars B m) x (gs ++ selGates B m off ++ termGates B m bo) h2
    (B + (2 * m - 1)) (x.length + (gs ++ selGates B m off ++ termGates B m bo).length)
    rfl hacc hvs hne]
  have hOR : orVars (vars x (gs ++ selGates B m off ++ termGates B m bo)) (termVars B m)
      = (List.range m).any (fun j => isUnary off j x && x.getD (bo + j) false) := by
    rw [show termVars B m = (List.range m).map (fun j => B + (2 * m - 1) + j) from rfl,
      orVars_map]
    apply any_eq_of_iff
    rw [List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨j, hj, hval⟩
      rw [List.mem_range] at hj
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [← termGates_val x gs hgs m off bo B hB hoff hrm hbm j hj]
      exact hval
    · rintro ⟨j, hj, hval⟩
      rw [List.mem_range] at hj
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [termGates_val x gs hgs m off bo B hB hoff hrm hbm j hj]
      exact hval
  rw [hOR]
  have hT0 : (vars x (gs ++ selGates B m off ++ termGates B m bo)).getD
        (B + (2 * m - 1)) false
      = (isUnary off 0 x && x.getD (bo + 0) false) := by
    have h := termGates_val x gs hgs m off bo B hB hoff hrm hbm 0 (by omega)
    rw [Nat.add_zero] at h
    exact h
  rw [hT0]
  rw [or_any_absorb hm (fun j => isUnary off j x && x.getD (bo + j) false)]
  have hk : decUnaryAt m off x < m := by
    have := decUnaryAt_le_of_top hm hpref htop
    omega
  have honehot : ∀ j, j < m → (isUnary off j x = true ↔ j = decUnaryAt m off x) := by
    intro j hj
    rw [isUnary_iff hpref hj]
    exact ⟨Eq.symm, Eq.symm⟩
  exact any_and_of_unique hk honehot

/-- Corolario en la forma «la fila lee el bit correcto». -/
theorem muxGates_read (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (m off bo B : Nat) (hB : B = x.length + gs.length) (hoff : off < B)
    (hrm : off + m ≤ x.length) (hbm : bo + m ≤ x.length)
    (hpref : prefUnit m off x) (htop : topZero m off x) (hm : 1 ≤ m) :
    (vars x (gs ++ muxGates B m off bo)).getD (B + (4 * m - 2)) false
      = x.getD (bo + decUnaryAt m off x) false :=
  (muxGates_val x gs hgs m off bo B hB hoff hrm hbm hpref htop hm).2

/-! ## 9. Ejemplos numéricos (fila de juguete: `L = 2`, `D = 1`, `cfgLen = 32`) -/

/-- El campo `input` empieza en `oInp 2 1 = 17` y su contenido en `20`. -/
example : oInp 2 1 = 17 := by decide

/-- La longitud de `input` en unario es 1 (`|input| = 1`). -/
example : decUnaryAt 3 (oInp 2 1) (encCfg 2 1 exCfg) = 1 := by decide

/-- El mux con el campo `|input|` como selector lee `input[1]` (relleno: `false`). -/
example : (vars (encCfg 2 1 exCfg) (muxGates 32 3 (oInp 2 1) 20)).getD
    (32 + 4 * 3 - 2) false
  = (encCfg 2 1 exCfg).getD (20 + decUnaryAt 3 (oInp 2 1) (encCfg 2 1 exCfg)) false := by
  decide

/-- El cursor `read = 1` (`oRd 2 1 = 8`): el mux lee `input[1] = false`. -/
example : decUnaryAt 3 (oRd 2 1) (encCfg 2 1 exCfg) = 1 := by decide

example : (vars (encCfg 2 1 exCfg) (muxGates 32 3 (oRd 2 1) 20)).getD
    (32 + 4 * 3 - 2) false = false := by decide

/-- `exCfg` (la configuración de juguete de `Config.lean`) es bien formada con `L = 2`,
`D = 1`. -/
theorem exCfg_wf : WF 2 1 exCfg := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  intro k hk
  simp only [exCfg, List.mem_singleton] at hk
  omega

/-- **No vacuidad del teorema del mux**: instancia de `muxGates_read` sobre la fila de
juguete, con el cursor `read` (`oRd 2 1 = 8`) como selector y el contenido de `input`
(`oInp 2 1 + 3 = 20`) como zona de datos. -/
example : (vars (encCfg 2 1 exCfg) (muxGates 32 3 (oRd 2 1) 20)).getD
      (32 + (4 * 3 - 2)) false
    = (encCfg 2 1 exCfg).getD (20 + decUnaryAt 3 (oRd 2 1) (encCfg 2 1 exCfg)) false := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have hf := form_of_sat (rowOK_sat hrow)
  -- los dos campos que hacen falta: `read` (oRd) es unario con tope
  have hrd1 : prefUnit 3 (oRd 2 1) (encCfg 2 1 exCfg) := by
    have := hf.2.2.2.2.2.1
    exact this
  have hrd2 : topZero 3 (oRd 2 1) (encCfg 2 1 exCfg) := hf.2.2.2.2.2.2.1
  have hlen : (encCfg 2 1 exCfg).length = 32 := by rw [encCfg_length]; decide
  have h := muxGates_read (encCfg 2 1 exCfg) []
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) 3 (oRd 2 1) 20 32
    (by simp [hlen]) (by decide) (by decide) (by decide) hrd1 hrd2 (by omega)
  simpa using h

end Riveros.Cx
