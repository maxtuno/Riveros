import Riveros.Tableau

/-!
# P14.4 (etapa 4b-pre) — Circuitos booleanos y Tseitin

La transición de la máquina plana **no es local en bits** de la fila: `istep` lee la
instrucción en `code pc` (un *dispatch* sobre `pc`) y `Op`/`Bound` leen bits de las
cintas a *posiciones variables* (`read`, `wread`). La manera estándar de convertir una
función booleana en CNF de tamaño lineal es pasar por un **circuito** (puertas `∧, ∨, ¬`)
y aplicar la transformación de Tseitin (una variable nueva por puerta, 2-3 cláusulas por
puerta).

Este módulo da:

1. `Gate` (puertas) y `Circuit` (aridad, lista de puertas, salida);
2. la semántica: `Gate.eval`, `vars` (valores de las variables: entradas y luego las
   puertas) y los lemas `vars_stable` (las entradas no cambian), `vars_length`,
   `vars_gate` (el valor de la puerta `k` es su función sobre el propio vector);
3. `gateClauses` (las cláusulas de una puerta): `gateClauses_holds` (si la variable vale
   su función, las cláusulas se satisfacen) y **`gateClauses_force`** (recíproco: las
   cláusulas fuerzan el valor);
4. `tseitinGates`, `tseitin`, `Circuit.wf` y la equivalencia central
   **`tseitin_sat_iff`**: con el circuito bien formado, la CNF de Tseitin es satisfacible
   respetando las entradas sii el circuito evalúa a `true`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## 1. Puertas y circuitos -/

/-- Puerta booleana: constante, conjunción, disyunción o negación. Los `Nat` son
referencias a variables (entradas o puertas anteriores). -/
inductive Gate where
  | const (b : Bool)
  | conj (a b : Nat)
  | disj (a b : Nat)
  | neg (a : Nat)
  deriving DecidableEq, Repr

/-- Variables que referencia una puerta. -/
def Gate.refs : Gate → List Nat
  | const _ => []
  | conj a b => [a, b]
  | disj a b => [a, b]
  | neg a => [a]

/-- Evaluación de una puerta con una asignación de variables. -/
def Gate.eval (valOf : Nat → Bool) : Gate → Bool
  | const b => b
  | conj a b => valOf a && valOf b
  | disj a b => valOf a || valOf b
  | neg a => !valOf a

/-- Dos asignaciones que coinciden en las referencias dan la misma evaluación. -/
theorem Gate.eval_congr {g : Gate} {f f' : Nat → Bool}
    (h : ∀ i, i ∈ g.refs → f i = f' i) : g.eval f = g.eval f' := by
  cases g with
  | const b => rfl
  | conj a b =>
      simp only [Gate.eval]
      rw [h a (by simp [Gate.refs]), h b (by simp [Gate.refs])]
  | disj a b =>
      simp only [Gate.eval]
      rw [h a (by simp [Gate.refs]), h b (by simp [Gate.refs])]
  | neg a =>
      simp only [Gate.eval]
      rw [h a (by simp [Gate.refs])]

/-- Circuito: aridad (número de variables de entrada), puertas en orden y variable de salida. -/
structure Circuit where
  arity : Nat
  gates : List Gate
  out : Nat
  deriving Repr

/-! ## 2. Valores de las variables -/

/-- Valores de todas las variables: entradas `v` y luego las puertas `gs`. -/
def vars (v : Word) : List Gate → Word
  | [] => v
  | g :: gs => vars (v ++ [g.eval (fun i => v.getD i false)]) gs

/-- Evaluación del circuito sobre un vector de entradas `x`. -/
def Circuit.eval (x : Word) (c : Circuit) : Bool := (vars x c.gates).getD c.out false

theorem vars_length : (v : Word) → (gs : List Gate) →
    (vars v gs).length = v.length + gs.length
  | v, [] => by simp [vars]
  | v, g :: gs => by
      rw [vars, vars_length (v ++ [g.eval (fun i => v.getD i false)]) gs,
        List.length_append, List.length_singleton, List.length_cons]
      omega

theorem getD_append_singleton (v : Word) (b : Bool) :
    (v ++ [b]).getD v.length false = b := by
  rw [getD_append_right _ _ (by simp)]
  rw [show v.length - v.length = 0 from by omega]
  rfl

/-- Las entradas no cambian al añadir puertas. -/
theorem vars_stable : (v : Word) → (gs : List Gate) → ∀ i, i < v.length →
    (vars v gs).getD i false = v.getD i false
  | v, [], i, _ => rfl
  | v, g :: gs, i, hi => by
      rw [vars]
      rw [vars_stable (v ++ [_]) gs i (by simp; omega)]
      rw [getD_append_left _ _ hi]

/-- El valor de la primera puerta. -/
theorem vars_head (v : Word) (g : Gate) (gs : List Gate) :
    (vars v (g :: gs)).getD v.length false = g.eval (fun i => v.getD i false) := by
  rw [vars, vars_stable _ gs v.length (by simp)]
  exact getD_append_singleton v _

/-- `vars` es asociativo. -/
theorem vars_append : (v : Word) → (gs₁ gs₂ : List Gate) →
    vars v (gs₁ ++ gs₂) = vars (vars v gs₁) gs₂
  | v, [], gs₂ => by simp [vars]
  | v, g :: gs₁, gs₂ => by
      rw [List.cons_append, vars, vars, vars_append (v ++ [_]) gs₁ gs₂]

/-- Las puertas añadidas después no cambian los valores anteriores. -/
theorem vars_append_getD (v : Word) (gs₁ : List Gate) :
    (gs₂ : List Gate) → ∀ i, i < (vars v gs₁).length →
      (vars v (gs₁ ++ gs₂)).getD i false = (vars v gs₁).getD i false := by
  intro gs₂ i hi
  rw [vars_append]
  exact vars_stable _ gs₂ i hi

/-- Trocear una lista por un índice. -/
theorem take_getElem_drop : (l : List α) → {k : Nat} → (hk : k < l.length) →
    l.take k ++ l[k] :: l.drop (k + 1) = l
  | [], k, hk => absurd hk (Nat.not_lt_zero _)
  | x :: xs, 0, _ => rfl
  | x :: xs, k + 1, hk => by
      rw [List.take_succ_cons, List.drop_succ_cons]
      have hk' : k < xs.length := by simp at hk; omega
      have ih := take_getElem_drop xs (k := k) hk'
      show x :: (xs.take k ++ xs[k] :: xs.drop (k + 1)) = x :: xs
      rw [ih]

theorem drop_eq_getElem_cons : (l : List α) → {k : Nat} → (hk : k < l.length) →
    l.drop k = l[k]'hk :: l.drop (k + 1)
  | [], k, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => by
      rw [List.drop_succ_cons, List.drop_succ_cons]
      have hk' : k < xs.length := by simp at hk; omega
      rw [drop_eq_getElem_cons xs hk']
      rfl

/-- **El valor de la puerta `k`**: en el vector completo vale su función evaluada sobre
ese mismo vector (siempre que sus referencias estén antes de ella). -/
theorem vars_gate (v : Word) (gs : List Gate) {k : Nat} (hk : k < gs.length)
    (hrefs : ∀ i, i ∈ (gs[k]'hk).refs → i < v.length + k) :
    (vars v gs).getD (v.length + k) false
      = (gs[k]'hk).eval (fun i => (vars v gs).getD i false) := by
  have hsplit : vars v gs = vars (vars v (gs.take k)) (gs[k] :: gs.drop (k + 1)) := by
    have h1 : vars v (gs.take k ++ gs.drop k)
        = vars (vars v (gs.take k)) (gs.drop k) := vars_append v (gs.take k) (gs.drop k)
    rw [drop_eq_getElem_cons gs hk] at h1
    rw [take_getElem_drop gs hk] at h1
    exact h1
  have hlen : (vars v (gs.take k)).length = v.length + k := by
    rw [vars_length, List.length_take, Nat.min_eq_left (by omega : k ≤ gs.length)]
  have hval : (vars v gs).getD (v.length + k) false
      = (gs[k]'hk).eval (fun i => (vars v (gs.take k)).getD i false) := by
    rw [hsplit, ← hlen, vars_head]
  rw [hval]
  apply Gate.eval_congr
  intro i hi
  have hlt := hrefs i hi
  have hi' : i < (vars v (gs.take k)).length := by omega
  have hA := vars_append_getD v (gs.take k) (gs[k] :: gs.drop (k + 1)) i hi'
  rw [vars_append] at hA
  rw [hsplit]
  exact hA.symm

/-! ## 3. Las cláusulas de una puerta (Tseitin) -/

/-- Cláusulas de una puerta `g`, cuya variable es `m + k`. -/
def gateClauses (m k : Nat) : Gate → Cnf
  | Gate.const b => [[(m + k, b)]]
  | Gate.conj a b =>
      [[(m + k, false), (a, true)], [(m + k, false), (b, true)],
        [(m + k, true), (a, false), (b, false)]]
  | Gate.disj a b =>
      [[(m + k, true), (a, false)], [(m + k, true), (b, false)],
        [(m + k, false), (a, true), (b, true)]]
  | Gate.neg a => [[(m + k, true), (a, true)], [(m + k, false), (a, false)]]

theorem clTrue_three {a b c : Lit} {v : Word} :
    clTrue [a, b, c] v = (litHolds a v || (litHolds b v || litHolds c v)) := by
  simp [clTrue, List.any_cons, List.any_nil]

/-- **Las cláusulas de una puerta se satisfacen** cuando su variable vale su función. -/
theorem gateClauses_holds (m k : Nat) (g : Gate) (v : Word)
    (hz : v.getD (m + k) false = g.eval (fun i => v.getD i false)) :
    cnfSat (gateClauses m k g) v = true := by
  cases g with
  | const b =>
      simp only [gateClauses, cnfSat, List.all_cons, List.all_nil, Bool.and_true,
        clTrue_single, litHolds, Gate.eval] at hz ⊢
      cases b <;> simp_all
  | conj a b =>
      simp only [gateClauses, cnfSat, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      refine ⟨?_, ?_, ?_⟩
      · rw [clTrue_pair]; simp only [litHolds_true, litHolds_false, Gate.eval] at hz ⊢
        cases h1 : v.getD a false <;> cases h2 : v.getD b false <;> simp_all
      · rw [clTrue_pair]; simp only [litHolds_true, litHolds_false, Gate.eval] at hz ⊢
        cases h1 : v.getD a false <;> cases h2 : v.getD b false <;> simp_all
      · rw [clTrue_three]; simp only [litHolds_true, litHolds_false, Gate.eval] at hz ⊢
        cases h1 : v.getD a false <;> cases h2 : v.getD b false <;> simp_all
  | disj a b =>
      simp only [gateClauses, cnfSat, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      refine ⟨?_, ?_, ?_⟩
      · rw [clTrue_pair]; simp only [litHolds_true, litHolds_false, Gate.eval] at hz ⊢
        cases h1 : v.getD a false <;> cases h2 : v.getD b false <;> simp_all
      · rw [clTrue_pair]; simp only [litHolds_true, litHolds_false, Gate.eval] at hz ⊢
        cases h1 : v.getD a false <;> cases h2 : v.getD b false <;> simp_all
      · rw [clTrue_three]; simp only [litHolds_true, litHolds_false, Gate.eval] at hz ⊢
        cases h1 : v.getD a false <;> cases h2 : v.getD b false <;> simp_all
  | neg a =>
      simp only [gateClauses, cnfSat, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [clTrue_pair]; simp only [litHolds_true, Gate.eval] at hz ⊢
        cases h1 : v.getD a false <;> simp_all
      · rw [clTrue_pair]; simp only [litHolds_false, Gate.eval] at hz ⊢
        cases h1 : v.getD a false <;> simp_all

/-- **Recíproco: las cláusulas de una puerta fuerzan su valor**. -/
theorem gateClauses_force (m k : Nat) (g : Gate) (v : Word)
    (h : cnfSat (gateClauses m k g) v = true) :
    v.getD (m + k) false = g.eval (fun i => v.getD i false) := by
  cases g with
  | const b =>
      simp only [gateClauses, cnfSat, List.all_cons, List.all_nil, Bool.and_true,
        clTrue_single, litHolds, Gate.eval] at h ⊢
      cases hv : v.getD (m + k) false <;> cases b <;> simp_all
  | conj a b =>
      simp only [gateClauses, cnfSat, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [clTrue_pair] at h1 h2
      rw [clTrue_three] at h3
      simp only [litHolds_true, litHolds_false, Gate.eval] at h1 h2 h3 ⊢
      cases hz : v.getD (m + k) false <;> cases ha : v.getD a false <;>
        cases hb : v.getD b false <;> simp_all
  | disj a b =>
      simp only [gateClauses, cnfSat, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [clTrue_pair] at h1 h2
      rw [clTrue_three] at h3
      simp only [litHolds_true, litHolds_false, Gate.eval] at h1 h2 h3 ⊢
      cases hz : v.getD (m + k) false <;> cases ha : v.getD a false <;>
        cases hb : v.getD b false <;> simp_all
  | neg a =>
      simp only [gateClauses, cnfSat, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rw [clTrue_pair] at h1 h2
      simp only [litHolds_true] at h1
      simp only [litHolds_false] at h2
      simp only [Gate.eval]
      cases hz : v.getD (m + k) false <;> cases ha : v.getD a false <;> simp_all

/-! ## 4. La CNF de Tseitin -/

/-- Cláusulas de todas las puertas. -/
def tseitinGates (m : Nat) (gs : List Gate) : Cnf :=
  (List.range gs.length).flatMap (fun k => gateClauses m k (gs.getD k (Gate.const false)))

/-- CNF de Tseitin: la salida debe ser `true` y cada puerta debe valer su función. -/
def tseitin (c : Circuit) : Cnf := [[(c.out, true)]] ++ tseitinGates c.arity c.gates

/-- Una puerta sólo referencia entradas o puertas anteriores. -/
def gateWF (m k : Nat) (g : Gate) : Bool := g.refs.all (fun i => i < m + k)

/-- Buena formación del circuito: referencias hacia atrás y salida existente. -/
def Circuit.wf (c : Circuit) : Bool :=
  (List.range c.gates.length).all
      (fun k => gateWF c.arity k (c.gates.getD k (Gate.const false)))
    && (c.out < c.arity + c.gates.length)

theorem gateWF_iff {m k : Nat} {g : Gate} :
    gateWF m k g = true ↔ ∀ i, i ∈ g.refs → i < m + k := by
  unfold gateWF
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq]

/-- Consecuencias de la buena formación. -/
theorem wf_gateRefs {c : Circuit} (hwf : c.wf = true) :
    ∀ k (hk : k < c.gates.length), ∀ i, i ∈ (c.gates[k]'hk).refs → i < c.arity + k := by
  intro k hk i hi
  unfold Circuit.wf at hwf
  rw [Bool.and_eq_true] at hwf
  have hall := (List.all_eq_true.mp hwf.1) k (List.mem_range.mpr hk)
  have hget : c.gates.getD k (Gate.const false) = c.gates[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  rw [hget] at hall
  exact (gateWF_iff.mp hall) i hi

theorem wf_out {c : Circuit} (hwf : c.wf = true) : c.out < c.arity + c.gates.length := by
  unfold Circuit.wf at hwf
  rw [Bool.and_eq_true] at hwf
  exact of_decide_eq_true hwf.2

/-- Las cláusulas de las puertas se satisfacen en el vector `vars x gs`. -/
theorem tseitinGates_holds (m : Nat) (gs : List Gate) (x : Word)
    (hx : x.length = m)
    (hrefs : ∀ k (hk : k < gs.length), ∀ i, i ∈ (gs[k]'hk).refs → i < m + k) :
    cnfSat (tseitinGates m gs) (vars x gs) = true := by
  unfold tseitinGates
  rw [cnfSat_flatMap, List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  have hget : gs.getD k (Gate.const false) = gs[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  rw [hget]
  apply gateClauses_holds
  have hrefs' : ∀ i, i ∈ (gs[k]'hk).refs → i < x.length + k := by
    intro i hi; rw [hx]; exact hrefs k hk i hi
  have h := vars_gate x gs hk hrefs'
  rw [hx] at h
  exact h

/-- **Extensión**: si el circuito evalúa a `true` sobre `x`, el vector de valores
`vars x gs` satisface la CNF de Tseitin. -/
theorem tseitin_of_eval (c : Circuit) (x : Word) (hx : x.length = c.arity)
    (hwf : c.wf = true) (he : c.eval x = true) :
    cnfSat (tseitin c) (vars x c.gates) = true := by
  unfold tseitin
  rw [cnfSat_append, Bool.and_eq_true]
  constructor
  · simp only [cnfSat, List.all_cons, List.all_nil, Bool.and_true]
    rw [clTrue_single, litHolds_true]
    exact he
  · exact tseitinGates_holds c.arity c.gates x hx (wf_gateRefs hwf)

/-- **Forzado**: si una asignación satisface la CNF de Tseitin, la variable `c.arity + k`
vale lo que calcula la puerta `k` sobre esa asignación. -/
theorem tseitin_force (c : Circuit) {v : Word} (hv : cnfSat (tseitin c) v = true) :
    ∀ k (hk : k < c.gates.length),
      v.getD (c.arity + k) false = (c.gates[k]'hk).eval (fun i => v.getD i false) := by
  have h1 : cnfSat (tseitinGates c.arity c.gates) v = true := by
    unfold tseitin at hv
    rw [cnfSat_append, Bool.and_eq_true] at hv
    exact hv.2
  intro k hk
  have hcl : cnfSat (gateClauses c.arity k (c.gates[k]'hk)) v = true := by
    unfold tseitinGates at h1
    rw [cnfSat_flatMap, List.all_eq_true] at h1
    have := h1 k (List.mem_range.mpr hk)
    have hget : c.gates.getD k (Gate.const false) = c.gates[k]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl
    rw [hget] at this
    exact this
  exact gateClauses_force c.arity k (c.gates[k]'hk) v hcl

/-- **Acuerdo**: si dos vectores coinciden en las entradas y ambos satisfacen las
ecuaciones de las puertas hasta `n`, coinciden en `arity + k` para `k < n`. -/
theorem agree_of_force : (c : Circuit) → (hwf : c.wf = true) → (v w : Word) →
    (∀ i, i < c.arity → v.getD i false = w.getD i false) →
    (∀ k (hk : k < c.gates.length),
      v.getD (c.arity + k) false = (c.gates[k]'hk).eval (fun i => v.getD i false)) →
    (∀ k (hk : k < c.gates.length),
      w.getD (c.arity + k) false = (c.gates[k]'hk).eval (fun i => w.getD i false)) →
    (n : Nat) → (hn : n ≤ c.gates.length) → ∀ k, k < n →
      v.getD (c.arity + k) false = w.getD (c.arity + k) false := by
  intro c hwf v w hin hv hw n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
      intro hn k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
      · exact ih (by omega) k hlt
      · subst heq
        have hkn : k < c.gates.length := by omega
        rw [hv k hkn, hw k hkn]
        apply Gate.eval_congr
        intro i hi
        have hlt := wf_gateRefs hwf k hkn i hi
        by_cases hia : i < c.arity
        · exact hin i hia
        · have hi' : i = c.arity + (i - c.arity) := by omega
          rw [hi']
          exact ih (by omega) (i - c.arity) (by omega)

/-- **`tseitin` es exacto**: hay una asignación que satisface la CNF de Tseitin y respeta
las entradas `x` sii el circuito evalúa a `true` sobre `x`. -/
theorem tseitin_sat_iff (c : Circuit) (hwf : c.wf = true) (x : Word)
    (hx : x.length = c.arity) :
    (∃ v, cnfSat (tseitin c) v = true
        ∧ ∀ i, i < c.arity → v.getD i false = x.getD i false)
      ↔ c.eval x = true := by
  constructor
  · rintro ⟨v, hv, hin⟩
    have hout := wf_out hwf
    have hvl := (tseitin_force c hv)
    -- `vars x c.gates` satisface las ecuaciones de las puertas
    have hwl : ∀ k (hk : k < c.gates.length),
        (vars x c.gates).getD (c.arity + k) false
          = (c.gates[k]'hk).eval (fun i => (vars x c.gates).getD i false) := by
      intro k hk
      have hrefs' : ∀ i, i ∈ (c.gates[k]'hk).refs → i < x.length + k := by
        intro i hi; rw [hx]; exact wf_gateRefs hwf k hk i hi
      have h := vars_gate x c.gates hk hrefs'
      rw [hx] at h
      exact h
    have hagree := agree_of_force c hwf v (vars x c.gates)
      (fun i hi => by
        rw [hin i hi]
        exact (vars_stable x c.gates i (by omega)).symm)
      hvl hwl c.gates.length (Nat.le_refl _)
    -- la salida vale `true` en `v`
    have hcl : v.getD c.out false = true := by
      have h1 : cnfSat [[(c.out, true)]] v = true := by
        unfold tseitin at hv
        rw [cnfSat_append, Bool.and_eq_true] at hv
        exact hv.1
      simp only [cnfSat, List.all_cons, List.all_nil, Bool.and_true,
        clTrue_single, litHolds_true] at h1
      exact h1
    by_cases ho : c.out < c.arity
    · show (vars x c.gates).getD c.out false = true
      rw [vars_stable x c.gates c.out (by omega), ← hin c.out ho]
      exact hcl
    · have hk : c.out - c.arity < c.gates.length := by omega
      show (vars x c.gates).getD c.out false = true
      rw [show c.out = c.arity + (c.out - c.arity) from by omega,
        ← hagree (c.out - c.arity) hk]
      rw [show c.arity + (c.out - c.arity) = c.out from by omega]
      exact hcl
  · intro he
    exact ⟨vars x c.gates, tseitin_of_eval c x hx hwf he,
      fun i hi => vars_stable x c.gates i (by omega)⟩

/-! ## 5. Ejemplos -/

/-- Circuito `x₀ ∧ (x₁ ∨ ¬x₀)`: aridad 2, 2 puertas, salida 3. -/
def exCircuit : Circuit :=
  { arity := 2, gates := [Gate.neg 0, Gate.disj 1 2, Gate.conj 0 3], out := 4 }

example : exCircuit.wf = true := by decide

/-- Sobre `x = [true, true]` el circuito vale `true` y su CNF de Tseitin es satisfacible. -/
example : exCircuit.eval [true, true] = true := by decide

example : cnfSat (tseitin exCircuit) [true, true, false, true, true] = true := by decide

/-- Sobre `x = [false, true]` el circuito vale `false` (la conjunción falla). -/
example : exCircuit.eval [false, true] = false := by decide

end Riveros.Cx
