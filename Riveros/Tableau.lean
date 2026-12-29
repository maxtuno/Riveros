import Riveros.Config

/-!
# P14.4 (etapa 4a) — Cláusulas y cláusulas estructurales de fila

La etapa 3 (`Config.lean`) codificó una configuración como vector de bits de longitud
`cfgLen L D`. Para el tableau de Cook–Levin falta escribir **cláusulas**. Este módulo
tiene tres partes:

1. el andamiaje de CNF sobre vectores de bits: `Lit`, `Cl`, `Cnf`, `litHolds`, `clTrue`,
   `cnfSat` y sus lemas;
2. las **cláusulas estructurales de fila**: las que obligan a que una fila sea exactamente
   `encCfg L D c` para alguna configuración bien formada `c`. Se leen enteras de la
   disposición de campos de `Config.lean` y no dependen del programa;
3. la equivalencia **`rowOK_iff`**: `rowOK L D v = true ↔ ∃ c, WF L D c ∧ v = encCfg L D c`.

## Familias de cláusulas

| familia | cláusula | efecto |
|---|---|---|
| `prefClauses m off` | `bit_i ∨ ¬bit_{i+1}`, `i < m-1` | el campo es un unario: no hay `false` seguido de `true` |
| `topClauses m off` | `¬bit_{m-1}` | el contador no llega a `m` (cabe en `L`) |
| `padClauses L off` | `¬cont_i ∨ bit_i`, `i < L` | el contenido tras la longitud es `false` |
| `tailClauses D L` | `len_j ∨ ¬celda_j[0]` | las celdas de pila vacías son `0` |

## El lema de forma (`bits_of_pref`)

Un campo unario está determinado por su **conteo**: si `bit_{i+1} → bit_i`, entonces
`bit_i = [i < k]` con `k = decUnaryAt m off v` (el número de bits `true`). Es la misma
función del decodificador de la etapa 3; por eso las cláusulas estructurales y `decCfg`
coinciden.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Las cláusulas de **transición**
(fila `t` → fila `t+1`) son la etapa 4b.
-/

namespace Riveros.Cx

/-! ## 1. Cláusulas sobre vectores de bits -/

/-- Literal: variable (posición del bit) y valor que la satisface. -/
abbrev Lit := Nat × Bool

/-- Cláusula: lista de literales (disyunción). -/
abbrev Cl := List Lit

/-- CNF: lista de cláusulas (conjunción). -/
abbrev Cnf := List Cl

/-- El literal `(i, b)` se satisface en `v` si el bit `i` vale `b` (fuera de rango: `false`). -/
def litHolds (l : Lit) (v : Word) : Bool := (v.getD l.1 false) == l.2

theorem litHolds_true (i : Nat) (v : Word) : litHolds (i, true) v = v.getD i false := by
  unfold litHolds
  cases v.getD i false <;> rfl

theorem litHolds_false (i : Nat) (v : Word) : litHolds (i, false) v = !v.getD i false := by
  unfold litHolds
  cases v.getD i false <;> rfl

/-- La cláusula se satisface: algún literal se satisface. -/
def clTrue (C : Cl) (v : Word) : Bool := C.any (fun l => litHolds l v)

/-- La CNF se satisface: todas las cláusulas se satisfacen. -/
def cnfSat (cs : Cnf) (v : Word) : Bool := cs.all (fun C => clTrue C v)

theorem cnfSat_iff {cs : Cnf} {v : Word} :
    cnfSat cs v = true ↔ ∀ C, C ∈ cs → clTrue C v = true :=
  List.all_eq_true

theorem cnfSat_append {cs₁ cs₂ : Cnf} {v : Word} :
    cnfSat (cs₁ ++ cs₂) v = (cnfSat cs₁ v && cnfSat cs₂ v) :=
  List.all_append

theorem cnfSat_flatMap {α : Type} {l : List α} {f : α → Cnf} {v : Word} :
    cnfSat (l.flatMap f) v = l.all (fun a => cnfSat (f a) v) :=
  List.all_flatMap

theorem clTrue_pair {a b : Lit} {v : Word} :
    clTrue [a, b] v = (litHolds a v || litHolds b v) := by
  simp [clTrue, List.any_cons, List.any_nil]

theorem clTrue_single {a : Lit} {v : Word} : clTrue [a] v = litHolds a v := by
  simp [clTrue, List.any_cons, List.any_nil]

/-- La conjunción de una lista de CNFs es la CNF de su concatenación. -/
theorem cnfSat_flatten {parts : List Cnf} {v : Word} :
    cnfSat parts.flatten v = true ↔ ∀ c, c ∈ parts → cnfSat c v = true := by
  unfold cnfSat
  rw [List.all_flatten]
  exact List.all_eq_true

/-! ## 2. Conteo y forma forzada de un campo unario -/

/-- Cota inferior: si `p` implica `q` sobre `l`, el conteo de `p` no supera el de `q`. -/
theorem countP_le_of_imp : (l : List Nat) → (p q : Nat → Bool) →
    (∀ x, x ∈ l → p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, p, q, h => by
      rw [List.countP_cons, List.countP_cons]
      have ih := countP_le_of_imp xs p q
        (fun y hy => h y (List.mem_cons_of_mem x hy))
      have hx : p x = true → q x = true := fun hp => h x List.mem_cons_self hp
      by_cases hp : p x = true
      · have hq := hx hp
        rw [ite_eq_left hp, ite_eq_left hq]
        omega
      · rw [ite_eq_right hp]
        by_cases hq : q x = true
        · rw [ite_eq_left hq]; omega
        · rw [ite_eq_right hq]; omega

/-- Propagación hacia abajo de un bit `true` en un unario. -/
theorem true_down (m : Nat) (f : Nat → Bool)
    (hmono : ∀ i, i + 1 < m → f (i + 1) = true → f i = true) :
    ∀ i, i < m → f i = true → ∀ j, j ≤ i → f j = true := by
  intro i
  induction i with
  | zero =>
      intro _ hf j hj
      have hj0 : j = 0 := by omega
      rw [hj0]; exact hf
  | succ i ih =>
      intro hi hf j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact ih (by omega) (hmono i hi hf) j (by omega)
      · rw [heq]; exact hf

/-- `Nat.min` (el de `countP_range_lt`) coincide con `min`; con `k ≤ m` vale `k`. -/
theorem natMin_eq_of_le {m k : Nat} (hk : k ≤ m) : Nat.min m k = k :=
  Nat.min_eq_right hk

theorem le_of_natMin_le {m k c : Nat} (hk : k ≤ m) (h : Nat.min m k ≤ c) : k ≤ c := by
  rw [natMin_eq_of_le hk] at h; exact h

theorem natMin_le_of_le {m k c : Nat} (hk : k ≤ m) (h : c ≤ Nat.min m k) : c ≤ k := by
  rw [natMin_eq_of_le hk] at h; exact h

/-- `getD` de una lista de `Nat` fuera de rango. -/
theorem getD_nat_of_length_le {l : List Nat} {i : Nat} (h : l.length ≤ i) :
    l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- Un campo unario: los bits `true` forman un prefijo. -/
def prefUnit (m off : Nat) (v : Word) : Prop :=
  ∀ i, i + 1 < m → v.getD (off + (i + 1)) false = true → v.getD (off + i) false = true

theorem decUnaryAt_le (m off : Nat) (v : Word) : decUnaryAt m off v ≤ m := by
  have h := List.countP_le_length (p := fun i => v.getD (off + i) false) (l := List.range m)
  rw [List.length_range] at h
  exact h

/-- **Forma forzada de un campo unario**: es `[i < k]` con `k` el número de bits `true`. -/
theorem bits_of_pref (m off : Nat) (v : Word) (hmono : prefUnit m off v) :
    ∀ i, i < m → v.getD (off + i) false = decide (i < decUnaryAt m off v) := by
  intro i hi
  by_cases hb : v.getD (off + i) false = true
  · have hdown := true_down m (fun j => v.getD (off + j) false) hmono i hi hb
    have h1 : (List.range m).countP (fun j => decide (j < i + 1)) ≤ decUnaryAt m off v := by
      refine countP_le_of_imp _ _ _ ?_
      intro x hx hpx
      rw [List.mem_range] at hx
      have hlt : x < i + 1 := decide_eq_true_eq.mp hpx
      exact hdown x (by omega)
    rw [countP_range_lt] at h1
    have h1' : i + 1 ≤ decUnaryAt m off v := le_of_natMin_le (by omega) h1
    have hlt : i < decUnaryAt m off v := Nat.lt_of_succ_le h1'
    rw [decide_eq_true hlt]
    exact hb
  · have hbf : v.getD (off + i) false = false := by
      cases h : v.getD (off + i) false <;> simp_all
    have h2 : decUnaryAt m off v ≤ (List.range m).countP (fun j => decide (j < i)) := by
      refine countP_le_of_imp _ _ _ ?_
      intro x hx hpx
      rw [List.mem_range] at hx
      by_cases hxi : x < i
      · exact decide_eq_true hxi
      · exfalso
        have hdown := true_down m (fun j => v.getD (off + j) false) hmono x hx hpx
        have hcontra := hdown i (by omega)
        rw [hbf] at hcontra
        exact Bool.noConfusion hcontra
    rw [countP_range_lt] at h2
    have h2' : decUnaryAt m off v ≤ i := natMin_le_of_le (by omega) h2
    have hnot : ¬ (i < decUnaryAt m off v) := by omega
    rw [decide_eq_false_iff_not.mpr hnot]
    exact hbf

/-- El tope del campo es `false`: el contador no llega a `m`. -/
def topZero (m off : Nat) (v : Word) : Prop := v.getD (off + (m - 1)) false = false

theorem decUnaryAt_le_of_top {m off : Nat} {v : Word} (hm1 : 1 ≤ m) (hm : prefUnit m off v)
    (ht : topZero m off v) : decUnaryAt m off v ≤ m - 1 := by
  have hb := bits_of_pref m off v hm (m - 1) (by omega)
  rw [ht] at hb
  have h := decide_eq_false_iff_not.mp hb.symm
  exact Nat.le_of_not_lt h

/-! ## 3. Las familias de cláusulas estructurales -/

/-- Cláusulas de unario: `bit_i ∨ ¬bit_{i+1}` para `i < m-1`. -/
def prefClauses (m off : Nat) : Cnf :=
  (List.range (m - 1)).map (fun i => [(off + i, true), (off + (i + 1), false)])

/-- Cláusulas de tope: `¬bit_{m-1}`. -/
def topClauses (m off : Nat) : Cnf := [[(off + (m - 1), false)]]

/-- Cláusulas de relleno: `¬cont_i ∨ bit_i` para `i < L`. -/
def padClauses (L off : Nat) : Cnf :=
  (List.range L).map (fun i => [(off + (L + 1) + i, false), (off + i, true)])

/-- Posición de la celda `j` de la pila. -/
def cellOff (L D j : Nat) : Nat := oCs L D + j * (L + 1)

/-- Cláusulas de pila: `len_j ∨ ¬celda_j[0]` (una celda vacía es `0`). -/
def tailClauses (D L : Nat) : Cnf :=
  (List.range D).map (fun j => [(oCsN L D + j, true), (cellOff L D j, false)])

theorem prefClauses_sat (m off : Nat) (v : Word) :
    cnfSat (prefClauses m off) v = true ↔ prefUnit m off v := by
  unfold prefClauses cnfSat
  rw [List.all_map, List.all_eq_true]
  constructor
  · intro h i hi hb
    have hmem : i ∈ List.range (m - 1) := List.mem_range.mpr (by omega)
    have hcl : clTrue [(off + i, true), (off + (i + 1), false)] v = true := h i hmem
    rw [clTrue_pair, litHolds_true, litHolds_false] at hcl
    rw [hb] at hcl
    simp only [Bool.not_true, Bool.or_false] at hcl
    exact hcl
  · intro h i hi
    rw [List.mem_range] at hi
    show clTrue [(off + i, true), (off + (i + 1), false)] v = true
    rw [clTrue_pair, litHolds_true, litHolds_false]
    cases hbi : v.getD (off + (i + 1)) false with
    | false => simp
    | true =>
        have h1 : v.getD (off + i) false = true := h i (by omega) hbi
        rw [h1]
        rfl

theorem topClauses_sat (m off : Nat) (v : Word) :
    cnfSat (topClauses m off) v = true ↔ topZero m off v := by
  unfold topClauses cnfSat topZero
  rw [List.all_cons, List.all_nil, Bool.and_true]
  show clTrue [(off + (m - 1), false)] v = true ↔ _
  rw [clTrue_single, litHolds_false]
  cases v.getD (off + (m - 1)) false <;> simp

/-- El contenido tras la longitud es `false`. -/
def padClosed (L off : Nat) (v : Word) : Prop :=
  ∀ i, i < L → v.getD (off + (L + 1) + i) false = true → v.getD (off + i) false = true

theorem padClauses_sat (L off : Nat) (v : Word) :
    cnfSat (padClauses L off) v = true ↔ padClosed L off v := by
  unfold padClauses cnfSat padClosed
  rw [List.all_map, List.all_eq_true]
  constructor
  · intro h i hi hc
    have hmem : i ∈ List.range L := List.mem_range.mpr hi
    have hcl : clTrue [(off + (L + 1) + i, false), (off + i, true)] v = true := h i hmem
    rw [clTrue_pair, litHolds_false, litHolds_true] at hcl
    rw [hc] at hcl
    simp only [Bool.not_true, Bool.false_or] at hcl
    exact hcl
  · intro h i hi
    have hi' : i < L := List.mem_range.mp hi
    show clTrue [(off + (L + 1) + i, false), (off + i, true)] v = true
    rw [clTrue_pair, litHolds_false, litHolds_true]
    cases hci : v.getD (off + (L + 1) + i) false with
    | false => simp
    | true =>
        have h1 : v.getD (off + i) false = true := h i hi' hci
        rw [h1]
        rfl

/-- Las celdas de pila vacías valen `0`. -/
def tailClosed (L D : Nat) (v : Word) : Prop :=
  ∀ j, j < D → v.getD (cellOff L D j) false = true → v.getD (oCsN L D + j) false = true

theorem tailClauses_sat (D L : Nat) (v : Word) :
    cnfSat (tailClauses D L) v = true ↔ tailClosed L D v := by
  unfold tailClauses cnfSat tailClosed
  rw [List.all_map, List.all_eq_true]
  constructor
  · intro h j hj hc
    have hmem : j ∈ List.range D := List.mem_range.mpr hj
    have hcl : clTrue [(oCsN L D + j, true), (cellOff L D j, false)] v = true := h j hmem
    rw [clTrue_pair, litHolds_true, litHolds_false] at hcl
    rw [hc] at hcl
    simp only [Bool.not_true, Bool.or_false] at hcl
    exact hcl
  · intro h j hj
    have hj' : j < D := List.mem_range.mp hj
    show clTrue [(oCsN L D + j, true), (cellOff L D j, false)] v = true
    rw [clTrue_pair, litHolds_true, litHolds_false]
    cases hcj : v.getD (cellOff L D j) false with
    | false => simp
    | true =>
        have h1 : v.getD (oCsN L D + j) false = true := h j hj' hcj
        rw [h1]
        rfl

/-! ## 4. La forma de fila -/

/-- Las piezas de las cláusulas estructurales de una fila (19 bloques). -/
def formPieces (L D : Nat) : List Cnf :=
  [ prefClauses (L + 1) (oPc L D)
  , topClauses (L + 1) (oPc L D)
  , prefClauses (D + 1) (oCsN L D)
  , topClauses (D + 1) (oCsN L D)
  , (List.range D).flatMap (fun j => prefClauses (L + 1) (cellOff L D j)
      ++ topClauses (L + 1) (cellOff L D j))
  , prefClauses (L + 1) (oRd L D)
  , topClauses (L + 1) (oRd L D)
  , prefClauses (L + 1) (oWrd L D)
  , topClauses (L + 1) (oWrd L D)
  , prefClauses (L + 1) (oInp L D)
  , topClauses (L + 1) (oInp L D)
  , padClauses L (oInp L D)
  , prefClauses (L + 1) (oWit L D)
  , topClauses (L + 1) (oWit L D)
  , padClauses L (oWit L D)
  , prefClauses (L + 1) (oAux L D)
  , topClauses (L + 1) (oAux L D)
  , padClauses L (oAux L D)
  , tailClauses D L ]

/-- Las cláusulas estructurales de una fila (`L` = cota de tamaño, `D` = pila). -/
def formClauses (L D : Nat) : Cnf := (formPieces L D).flatten

/-- `rowOK L D v`: `v` es una fila del tableau: `cfgLen L D` bits y forma de campos. -/
def rowOK (L D : Nat) (v : Word) : Bool :=
  (v.length == cfgLen L D) && cnfSat (formClauses L D) v

theorem rowOK_length {L D : Nat} {v : Word} (h : rowOK L D v = true) :
    v.length = cfgLen L D := by
  unfold rowOK at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem rowOK_sat {L D : Nat} {v : Word} (h : rowOK L D v = true) :
    cnfSat (formClauses L D) v = true := by
  unfold rowOK at h
  rw [Bool.and_eq_true] at h
  exact h.2

/-- Las cláusulas de unario se satisfacen si el campo es `decide (i < k)`. -/
theorem pref_sat_of_decide {m off k : Nat} {v : Word}
    (h : ∀ i, i < m → v.getD (off + i) false = decide (i < k)) :
    cnfSat (prefClauses m off) v = true := by
  rw [prefClauses_sat]
  intro i hi hb
  rw [h (i + 1) hi] at hb
  rw [h i (by omega)]
  by_cases hk : i + 1 < k
  · exact decide_eq_true (by omega)
  · rw [decide_eq_false hk] at hb
    exact Bool.noConfusion hb

theorem top_sat_of_decide {m off k : Nat} {v : Word} (hm1 : 1 ≤ m) (hk : k ≤ m - 1)
    (h : ∀ i, i < m → v.getD (off + i) false = decide (i < k)) :
    cnfSat (topClauses m off) v = true := by
  rw [topClauses_sat, topZero, h (m - 1) (by omega)]
  exact decide_eq_false (by omega)

/-! ## 5. Hacia adelante: `encCfg` de una configuración bien formada es una fila -/

/-- **Hacia adelante**: una configuración bien formada da una fila válida. -/
theorem rowOK_enc {L D : Nat} {c : Cfg} (h : WF L D c) : rowOK L D (encCfg L D c) = true := by
  obtain ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwt, hax⟩ := h
  have hcells : ∀ j, j < D → c.cs.getD j 0 ≤ L := fun j _ => getD_le_of_mem_le hmem j
  unfold rowOK
  rw [Bool.and_eq_true, beq_iff_eq]
  refine ⟨encCfg_length L D c, ?_⟩
  rw [formClauses, cnfSat_flatten]
  intro cl hcl
  simp only [formPieces, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- pc: unario
    exact pref_sat_of_decide (fun i hi => by
      rw [show oPc L D + i = i from by simp [oPc]]
      exact encCfg_pc hi)
  · -- pc: tope
    exact top_sat_of_decide (by omega) hpc (fun i hi => by
      rw [show oPc L D + i = i from by simp [oPc]]
      exact encCfg_pc hi)
  · -- |cs|: unario
    exact pref_sat_of_decide (fun i hi => encCfg_csN hi)
  · -- |cs|: tope
    exact top_sat_of_decide (by omega) hcs (fun i hi => encCfg_csN hi)
  · -- celdas de la pila
    rw [cnfSat_flatMap, List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [cnfSat_append, Bool.and_eq_true]
    constructor
    · exact pref_sat_of_decide (k := c.cs.getD j 0) (fun i hi => by
        rw [show cellOff L D j + i = oCs L D + (j * (L + 1) + i) from by unfold cellOff; omega]
        exact encCfg_stack hcs hj hi)
    · exact top_sat_of_decide (by omega) (hcells j hj) (fun i hi => by
        rw [show cellOff L D j + i = oCs L D + (j * (L + 1) + i) from by unfold cellOff; omega]
        exact encCfg_stack hcs hj hi)
  · exact pref_sat_of_decide (fun i hi => encCfg_rd hi)
  · exact top_sat_of_decide (by omega) hrd (fun i hi => encCfg_rd hi)
  · exact pref_sat_of_decide (fun i hi => encCfg_wrd hi)
  · exact top_sat_of_decide (by omega) hwr (fun i hi => encCfg_wrd hi)
  · exact pref_sat_of_decide (fun i hi => encCfg_inp_len hi)
  · exact top_sat_of_decide (by omega) hinp (fun i hi => encCfg_inp_len hi)
  · -- input: relleno
    rw [padClauses_sat]
    intro i hi hc
    rw [encCfg_inp_bit hi] at hc
    rw [encCfg_inp_len (by omega : i < L + 1)]
    by_cases hli : i < c.st.input.length
    · exact decide_eq_true hli
    · rw [decide_eq_false hli]
      rw [getD_of_length_le (w := c.st.input) (by omega)] at hc
      exact Bool.noConfusion hc
  · exact pref_sat_of_decide (fun i hi => encCfg_wit_len hi)
  · exact top_sat_of_decide (by omega) hwt (fun i hi => encCfg_wit_len hi)
  · rw [padClauses_sat]
    intro i hi hc
    rw [encCfg_wit_bit hi] at hc
    rw [encCfg_wit_len (by omega : i < L + 1)]
    by_cases hli : i < c.st.wit.length
    · exact decide_eq_true hli
    · rw [decide_eq_false hli]
      rw [getD_of_length_le (w := c.st.wit) (by omega)] at hc
      exact Bool.noConfusion hc
  · exact pref_sat_of_decide (fun i hi => encCfg_aux_len hi)
  · exact top_sat_of_decide (by omega) hax (fun i hi => encCfg_aux_len hi)
  · rw [padClauses_sat]
    intro i hi hc
    rw [encCfg_aux_bit hi] at hc
    rw [encCfg_aux_len (by omega : i < L + 1)]
    by_cases hli : i < c.st.aux.length
    · exact decide_eq_true hli
    · rw [decide_eq_false hli]
      rw [getD_of_length_le (w := c.st.aux) (by omega)] at hc
      exact Bool.noConfusion hc
  · -- pila: celdas vacías
    rw [tailClauses_sat]
    intro j hj hc
    have e : cellOff L D j = oCs L D + (j * (L + 1) + 0) := by unfold cellOff; omega
    rw [e, encCfg_stack hcs hj (by omega : 0 < L + 1)] at hc
    rw [encCfg_csN (by omega : j < D + 1)]
    by_cases hjlen : j < c.cs.length
    · exact decide_eq_true hjlen
    · rw [decide_eq_false hjlen]
      rw [getD_nat_of_length_le (by omega)] at hc
      exact Bool.noConfusion hc

/-! ## 6. Hacia atrás: toda fila válida es `encCfg` de una configuración bien formada -/

/-- `readBits` como trozo de `range`. -/
theorem readBits_shift : (k : Nat) → (off : Nat) → (v : Word) →
    readBits k off v = (List.range k).map (fun i => v.getD (off + i) false)
  | 0, _, _ => rfl
  | k + 1, off, v => by
      show v.getD off false :: readBits k (off + 1) v
        = (List.range (k + 1)).map (fun i => v.getD (off + i) false)
      rw [List.range_succ_eq_map, List.map_cons, readBits_shift k (off + 1) v, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      show v.getD (off + 1 + j) false = v.getD (off + Nat.succ j) false
      rw [show off + 1 + j = off + (j + 1) from by omega]

theorem readBits_length' : (k : Nat) → (off : Nat) → (v : Word) →
    (readBits k off v).length = k
  | 0, _, _ => rfl
  | k + 1, off, v => by
      show (v.getD off false :: readBits k (off + 1) v).length = k + 1
      rw [List.length_cons, readBits_length' k (off + 1) v]

theorem readBits_getD_lt : (k : Nat) → (off i : Nat) → (v : Word) → i < k →
    (readBits k off v).getD i false = v.getD (off + i) false
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, off, i, v, h => by
      cases i with
      | zero => rfl
      | succ j =>
          show (readBits k (off + 1) v).getD j false = v.getD (off + (j + 1)) false
          rw [readBits_getD_lt k (off + 1) j v (by omega)]
          rw [show off + 1 + j = off + (j + 1) from by omega]

theorem readBits_getD_ge : (k : Nat) → (off i : Nat) → (v : Word) → k ≤ i →
    (readBits k off v).getD i false = false
  | 0, _, i, _, _ => by show ([] : Word).getD i false = false; rfl
  | k + 1, off, i, v, h => by
      cases i with
      | zero => omega
      | succ j => exact readBits_getD_ge k (off + 1) j v (by omega)

/-- `getD` de una lista de `Bool` dentro de rango. -/
theorem getD_eq_getElem' {l : Word} {i : Nat} (h : i < l.length) :
    l.getD i false = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- Un elemento de un `take` está en la lista. -/
theorem mem_take_imp : ∀ {α : Type} {n : Nat} {l : List α} {a : α},
    a ∈ List.take n l → a ∈ l
  | _, 0, _, _, h => by simp at h
  | _, _ + 1, [], _, h => by simp at h
  | _, n + 1, x :: xs, a, h => by
      rw [List.take_succ_cons] at h
      rw [List.mem_cons] at h ⊢
      rcases h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (mem_take_imp h')

/-- Las 19 condiciones de forma que dan las cláusulas estructurales. -/
theorem form_of_sat {L D : Nat} {v : Word} (h : cnfSat (formClauses L D) v = true) :
    prefUnit (L + 1) (oPc L D) v ∧ topZero (L + 1) (oPc L D) v
    ∧ prefUnit (D + 1) (oCsN L D) v ∧ topZero (D + 1) (oCsN L D) v
    ∧ (∀ j, j < D → prefUnit (L + 1) (cellOff L D j) v ∧ topZero (L + 1) (cellOff L D j) v)
    ∧ prefUnit (L + 1) (oRd L D) v ∧ topZero (L + 1) (oRd L D) v
    ∧ prefUnit (L + 1) (oWrd L D) v ∧ topZero (L + 1) (oWrd L D) v
    ∧ prefUnit (L + 1) (oInp L D) v ∧ topZero (L + 1) (oInp L D) v ∧ padClosed L (oInp L D) v
    ∧ prefUnit (L + 1) (oWit L D) v ∧ topZero (L + 1) (oWit L D) v ∧ padClosed L (oWit L D) v
    ∧ prefUnit (L + 1) (oAux L D) v ∧ topZero (L + 1) (oAux L D) v ∧ padClosed L (oAux L D) v
    ∧ tailClosed L D v := by
  rw [formClauses, cnfSat_flatten] at h
  have hpc1 := (prefClauses_sat (L + 1) (oPc L D) v).mp (h _ (by simp [formPieces]))
  have hpc2 := (topClauses_sat (L + 1) (oPc L D) v).mp (h _ (by simp [formPieces]))
  have hcs1 := (prefClauses_sat (D + 1) (oCsN L D) v).mp (h _ (by simp [formPieces]))
  have hcs2 := (topClauses_sat (D + 1) (oCsN L D) v).mp (h _ (by simp [formPieces]))
  have hcell : cnfSat ((List.range D).flatMap (fun j => prefClauses (L + 1) (cellOff L D j)
      ++ topClauses (L + 1) (cellOff L D j))) v = true := h _ (by simp [formPieces])
  have hcells : ∀ j, j < D →
      prefUnit (L + 1) (cellOff L D j) v ∧ topZero (L + 1) (cellOff L D j) v := by
    intro j hj
    rw [cnfSat_flatMap, List.all_eq_true] at hcell
    have hh := hcell j (List.mem_range.mpr hj)
    rw [cnfSat_append, Bool.and_eq_true] at hh
    exact ⟨(prefClauses_sat (L + 1) (cellOff L D j) v).mp hh.1,
      (topClauses_sat (L + 1) (cellOff L D j) v).mp hh.2⟩
  exact ⟨hpc1, hpc2, hcs1, hcs2, hcells,
    (prefClauses_sat (L + 1) (oRd L D) v).mp (h _ (by simp [formPieces])),
    (topClauses_sat (L + 1) (oRd L D) v).mp (h _ (by simp [formPieces])),
    (prefClauses_sat (L + 1) (oWrd L D) v).mp (h _ (by simp [formPieces])),
    (topClauses_sat (L + 1) (oWrd L D) v).mp (h _ (by simp [formPieces])),
    (prefClauses_sat (L + 1) (oInp L D) v).mp (h _ (by simp [formPieces])),
    (topClauses_sat (L + 1) (oInp L D) v).mp (h _ (by simp [formPieces])),
    (padClauses_sat L (oInp L D) v).mp (h _ (by simp [formPieces])),
    (prefClauses_sat (L + 1) (oWit L D) v).mp (h _ (by simp [formPieces])),
    (topClauses_sat (L + 1) (oWit L D) v).mp (h _ (by simp [formPieces])),
    (padClauses_sat L (oWit L D) v).mp (h _ (by simp [formPieces])),
    (prefClauses_sat (L + 1) (oAux L D) v).mp (h _ (by simp [formPieces])),
    (topClauses_sat (L + 1) (oAux L D) v).mp (h _ (by simp [formPieces])),
    (padClauses_sat L (oAux L D) v).mp (h _ (by simp [formPieces])),
    (tailClauses_sat D L v).mp (h _ (by simp [formPieces]))⟩

/-- La longitud de la pila decodificada es el conteo del campo `|cs|`. -/
theorem decCfg_cs_length {L D : Nat} {v : Word} (h : rowOK L D v = true) :
    (decCfg L D v).cs.length = decUnaryAt (D + 1) (oCsN L D) v := by
  have hf := form_of_sat (rowOK_sat h)
  obtain ⟨_, _, c1, c2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hf
  have hle : decUnaryAt (D + 1) (oCsN L D) v ≤ D :=
    decUnaryAt_le_of_top (by omega) c1 c2
  change (List.take (decUnaryAt (D + 1) (oCsN L D) v)
      (List.map (fun j => decUnaryAt (L + 1) (cellOff L D j) v) (List.range D))).length = _
  rw [List.length_take, List.length_map, List.length_range, Nat.min_eq_left hle]

/-- La celda `q` de la pila decodificada es el conteo de su campo unario. -/
theorem decCfg_cs_getD {L D : Nat} {v : Word} (h : rowOK L D v = true) {q : Nat} (hq : q < D) :
    (decCfg L D v).cs.getD q 0 = decUnaryAt (L + 1) (cellOff L D q) v := by
  have hf := form_of_sat (rowOK_sat h)
  obtain ⟨_, _, c1, c2, hcells, _, _, _, _, _, _, _, _, _, _, _, _, _, tc⟩ := hf
  have hle : decUnaryAt (D + 1) (oCsN L D) v ≤ D := decUnaryAt_le_of_top (by omega) c1 c2
  have hlen : (decCfg L D v).cs.length = decUnaryAt (D + 1) (oCsN L D) v :=
    decCfg_cs_length h
  by_cases hlt : q < decUnaryAt (D + 1) (oCsN L D) v
  · change (List.take (decUnaryAt (D + 1) (oCsN L D) v)
        (List.map (fun j => decUnaryAt (L + 1) (cellOff L D j) v) (List.range D))).getD q 0
        = decUnaryAt (L + 1) (cellOff L D q) v
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hlt, List.getElem?_map,
      List.getElem?_range hq]
    rfl
  · rw [getD_nat_of_length_le (by omega)]
    have hzero : decUnaryAt (L + 1) (cellOff L D q) v = 0 := by
      cases Nat.eq_zero_or_pos (decUnaryAt (L + 1) (cellOff L D q) v) with
      | inl h => exact h
      | inr hpos =>
      exfalso
      have hbit := bits_of_pref (L + 1) (cellOff L D q) v (hcells q hq).1 0 (by omega)
      rw [Nat.add_zero, decide_eq_true hpos] at hbit
      have hb2 := tc q hq hbit
      have hb3 := bits_of_pref (D + 1) (oCsN L D) v c1 q (by omega)
      rw [hb3, decide_eq_true_eq] at hb2
      omega
    rw [hzero]

/-- Lectura del campo de datos: `dataField` y el vector coinciden. -/
theorem dataField_getD_eq {L : Nat} {v : Word} {off : Nat} {k : Nat}
    (hpref : prefUnit (L + 1) off v) (hpad : padClosed L off v)
    (hk : k = decUnaryAt (L + 1) off v)
    {t : Nat} (ht : t < (L + 1) + L) :
    (dataField L (readBits k (off + (L + 1)) v)).getD t false = v.getD (off + t) false := by
  subst hk
  by_cases h1 : t < L + 1
  · rw [dataField_getD_len h1, readBits_length']
    exact (bits_of_pref (L + 1) off v hpref t h1).symm
  · have hge : L + 1 ≤ t := by omega
    obtain ⟨j, hj⟩ : ∃ j, t = (L + 1) + j := ⟨t - (L + 1), by omega⟩
    subst hj
    have hjL : j < L := by omega
    rw [show off + ((L + 1) + j) = off + (L + 1) + j from by omega]
    rw [dataField_getD_bit j]
    by_cases hjn : j < decUnaryAt (L + 1) off v
    · rw [readBits_getD_lt _ _ _ _ hjn]
    · rw [readBits_getD_ge _ _ _ _ (by omega)]
      have hfalse : v.getD (off + (L + 1) + j) false = false := by
        cases hv : v.getD (off + (L + 1) + j) false with
        | false => rfl
        | true =>
            have hp := hpad j hjL hv
            rw [bits_of_pref (L + 1) off v hpref j (by omega), decide_eq_true_eq] at hp
            omega
      rw [hfalse]

/-- Los tres bits de bandera del vector. -/
theorem flags_getD_eq (L D : Nat) (v : Word) {t : Nat} (ht : t < 3) :
    ([v.getD (oFl L D) false, v.getD (oFl L D + 1) false, v.getD (oFl L D + 2) false] :
      List Bool).getD t false = v.getD (oFl L D + t) false := by
  cases t with
  | zero => rfl
  | succ t1 => cases t1 with
    | zero => rfl
    | succ t2 => cases t2 with
      | zero => rfl
      | succ t3 => omega

/-- **`encBit` de la decodificación recupera el vector**. -/
theorem encBit_decCfg {L D : Nat} {v : Word} (h : rowOK L D v = true) :
    ∀ i, i < cfgLen L D → encBit L D (decCfg L D v) i = v.getD i false := by
  intro i hi
  have hf := form_of_sat (rowOK_sat h)
  obtain ⟨p1, p2, c1, c2, hcells, r1, r2, w1, w2, i1, i2, ipad, t1, t2, tpad, a1, a2,
    apad, tc⟩ := hf
  have hcsle : (decCfg L D v).cs.length ≤ D := by
    rw [decCfg_cs_length h]; exact decUnaryAt_le_of_top (by omega) c1 c2
  unfold encBit
  by_cases h1 : i < oCsN L D
  · rw [ite_eq_left h1]
    have hlt : i < L + 1 := h1
    show (unary (L + 1) (decUnaryAt (L + 1) (oPc L D) v)).getD i false = v.getD i false
    rw [unary_getD hlt]
    have hb := bits_of_pref (L + 1) (oPc L D) v p1 i hlt
    rw [show oPc L D + i = i from by simp [oPc]] at hb
    rw [← hb]
  rw [ite_eq_right h1]
  by_cases h2 : i < oCs L D
  · rw [ite_eq_left h2]
    have hlt : i - oCsN L D < D + 1 := by
      have := oCs_eq L D; omega
    rw [show (decCfg L D v).cs.length = decUnaryAt (D + 1) (oCsN L D) v from
      decCfg_cs_length h, unary_getD hlt]
    have hb := bits_of_pref (D + 1) (oCsN L D) v c1 (i - oCsN L D) hlt
    rw [show oCsN L D + (i - oCsN L D) = i from by omega] at hb
    rw [← hb]
  rw [ite_eq_right h2]
  by_cases h3 : i < oRd L D
  · rw [ite_eq_left h3]
    have hqr : (i - oCs L D) / (L + 1) * (L + 1) + (i - oCs L D) % (L + 1)
        = i - oCs L D := by
      have hh := Nat.div_add_mod (i - oCs L D) (L + 1)
      rw [Nat.mul_comm (L + 1) ((i - oCs L D) / (L + 1))] at hh
      exact hh
    have hrlt : (i - oCs L D) % (L + 1) < L + 1 := Nat.mod_lt _ (by omega)
    have hqD : (i - oCs L D) / (L + 1) < D := by
      have hRd : oRd L D = oCs L D + D * (L + 1) := rfl
      have hnD : i - oCs L D < D * (L + 1) := by omega
      have hmul : (L + 1) * ((i - oCs L D) / (L + 1)) < (L + 1) * D := by
        have h1 : (L + 1) * ((i - oCs L D) / (L + 1)) ≤ i - oCs L D := by
          have hq' := Nat.div_add_mod (i - oCs L D) (L + 1)
          omega
        rw [Nat.mul_comm D (L + 1)] at hnD
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    rw [← hqr, stackField_getD (decCfg L D v).cs D ((i - oCs L D) / (L + 1))
      ((i - oCs L D) % (L + 1)) hcsle hqD hrlt, decCfg_cs_getD h hqD]
    have hb := bits_of_pref (L + 1) (cellOff L D ((i - oCs L D) / (L + 1))) v
      (hcells _ hqD).1 ((i - oCs L D) % (L + 1)) hrlt
    have hidx : cellOff L D ((i - oCs L D) / (L + 1)) + (i - oCs L D) % (L + 1) = i := by
      show oCs L D + (i - oCs L D) / (L + 1) * (L + 1) + (i - oCs L D) % (L + 1) = i
      omega
    rw [hidx] at hb
    rw [← hb]
  rw [ite_eq_right h3]
  by_cases h4 : i < oWrd L D
  · rw [ite_eq_left h4]
    have hlt : i - oRd L D < L + 1 := by
      have := oWrd_eq L D; omega
    show (unary (L + 1) (decUnaryAt (L + 1) (oRd L D) v)).getD (i - oRd L D) false = v.getD i false
    rw [unary_getD hlt]
    have hb := bits_of_pref (L + 1) (oRd L D) v r1 (i - oRd L D) hlt
    rw [show oRd L D + (i - oRd L D) = i from by omega] at hb
    rw [← hb]
  rw [ite_eq_right h4]
  by_cases h5 : i < oFl L D
  · rw [ite_eq_left h5]
    have hlt : i - oWrd L D < L + 1 := by
      have := oFl_eq L D; omega
    show (unary (L + 1) (decUnaryAt (L + 1) (oWrd L D) v)).getD (i - oWrd L D) false = v.getD i false
    rw [unary_getD hlt]
    have hb := bits_of_pref (L + 1) (oWrd L D) v w1 (i - oWrd L D) hlt
    rw [show oWrd L D + (i - oWrd L D) = i from by omega] at hb
    rw [← hb]
  rw [ite_eq_right h5]
  by_cases h6 : i < oInp L D
  · rw [ite_eq_left h6]
    have hlt : i - oFl L D < 3 := by
      have := oInp_eq L D; omega
    show ([v.getD (oFl L D) false, v.getD (oFl L D + 1) false,
        v.getD (oFl L D + 2) false] : List Bool).getD (i - oFl L D) false = v.getD i false
    rw [flags_getD_eq L D v hlt]
    rw [show oFl L D + (i - oFl L D) = i from by omega]
  rw [ite_eq_right h6]
  by_cases h7 : i < oWit L D
  · rw [ite_eq_left h7]
    have hlt : i - oInp L D < (L + 1) + L := by
      have := oWit_eq L D; omega
    exact (dataField_getD_eq (k := decUnaryAt (L + 1) (oInp L D) v) i1 ipad rfl hlt).trans
      (congrArg (fun x => v.getD x false) (by omega))
  rw [ite_eq_right h7]
  by_cases h8 : i < oAux L D
  · rw [ite_eq_left h8]
    have hlt : i - oWit L D < (L + 1) + L := by
      have := oAux_eq L D; omega
    exact (dataField_getD_eq (k := decUnaryAt (L + 1) (oWit L D) v) t1 tpad rfl hlt).trans
      (congrArg (fun x => v.getD x false) (by omega))
  rw [ite_eq_right h8]
  by_cases h9 : i < cfgLen L D
  · rw [ite_eq_left h9]
    have hlt : i - oAux L D < (L + 1) + L := by
      have := cfgLen_eq L D; omega
    exact (dataField_getD_eq (k := decUnaryAt (L + 1) (oAux L D) v) a1 apad rfl hlt).trans
      (congrArg (fun x => v.getD x false) (by omega))
  rw [ite_eq_right h9]
  omega

/-- **La codificación de la decodificación recupera el vector**. -/
theorem encCfg_decCfg {L D : Nat} {v : Word} (h : rowOK L D v = true) :
    encCfg L D (decCfg L D v) = v := by
  have hlen := rowOK_length h
  apply List.ext_getElem
  · rw [encCfg_length, hlen]
  · intro i h1 h2
    have hi : i < cfgLen L D := by rw [← hlen]; exact h2
    rw [← getD_eq_getElem' h1, ← getD_eq_getElem' h2, encCfg_getD hi]
    exact encBit_decCfg h i hi

/-- **La decodificación de una fila válida es una configuración bien formada**. -/
theorem wf_decCfg {L D : Nat} {v : Word} (h : rowOK L D v = true) : WF L D (decCfg L D v) := by
  have hf := form_of_sat (rowOK_sat h)
  obtain ⟨p1, p2, c1, c2, hcells, r1, r2, w1, w2, i1, i2, ipad, t1, t2, tpad, a1, a2,
    apad, tc⟩ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show decUnaryAt (L + 1) (oPc L D) v ≤ L
    exact decUnaryAt_le_of_top (by omega) p1 p2
  · rw [decCfg_cs_length h]
    exact decUnaryAt_le_of_top (by omega) c1 c2
  · intro k hk
    have h1 : k ∈ List.map (fun j => decUnaryAt (L + 1) (cellOff L D j) v) (List.range D) :=
      mem_take_imp hk
    rw [List.mem_map] at h1
    obtain ⟨j, hj, rfl⟩ := h1
    rw [List.mem_range] at hj
    exact decUnaryAt_le_of_top (by omega) (hcells j hj).1 (hcells j hj).2
  · show decUnaryAt (L + 1) (oRd L D) v ≤ L
    exact decUnaryAt_le_of_top (by omega) r1 r2
  · show decUnaryAt (L + 1) (oWrd L D) v ≤ L
    exact decUnaryAt_le_of_top (by omega) w1 w2
  · show (readBits (decUnaryAt (L + 1) (oInp L D) v) (oInp L D + (L + 1)) v).length ≤ L
    rw [readBits_length']
    exact decUnaryAt_le_of_top (by omega) i1 i2
  · show (readBits (decUnaryAt (L + 1) (oWit L D) v) (oWit L D + (L + 1)) v).length ≤ L
    rw [readBits_length']
    exact decUnaryAt_le_of_top (by omega) t1 t2
  · show (readBits (decUnaryAt (L + 1) (oAux L D) v) (oAux L D + (L + 1)) v).length ≤ L
    rw [readBits_length']
    exact decUnaryAt_le_of_top (by omega) a1 a2

/-- **`rowOK` es exactamente «ser `encCfg` de una configuración bien formada»**. -/
theorem rowOK_iff {L D : Nat} {v : Word} :
    rowOK L D v = true ↔ ∃ c, WF L D c ∧ v = encCfg L D c := by
  constructor
  · intro h
    exact ⟨decCfg L D v, wf_decCfg h, (encCfg_decCfg h).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact rowOK_enc hc

/-! ## 7. Ejemplos -/

/-- La fila de la configuración de juguete de Config.lean es una fila válida. -/
example : rowOK 2 1 (encCfg 2 1 exCfg) = true := by decide

/-- Y su decodificación la recupera. -/
example : decCfg 2 1 (encCfg 2 1 exCfg) = exCfg := by decide

/-- Una fila con el campo pc lleno de unos no es válida: pc no puede llegar a L+1. -/
example : rowOK 2 1 (List.replicate 3 true ++ List.replicate 29 false) = false := by decide

/-! ## 8. Despacho unario: `campo = j` es una condición de dos bits -/

/-- Un unario bien formado (prefijo + tope) vale `j` sii el bit `j` es `false` y el
anterior es `true` (o `j = 0`). Es la razón por la que el *dispatch* sobre `pc` en el
tableau es local: `pc = j` es una condición de dos bits de la fila. -/
theorem unary_val_iff {m off j : Nat} {v : Word} (hpref : prefUnit m off v)
    (hj : j < m) :
    decUnaryAt m off v = j ↔
      v.getD (off + j) false = false ∧ (j = 0 ∨ v.getD (off + (j - 1)) false = true) := by
  have hb := fun i (hi : i < m) => bits_of_pref m off v hpref i hi
  constructor
  · intro hk
    refine ⟨?_, ?_⟩
    · rw [hb j hj, hk, decide_eq_false (by omega)]
    · by_cases hj0 : j = 0
      · exact Or.inl hj0
      · refine Or.inr ?_
        rw [hb (j - 1) (by omega), decide_eq_true (by omega)]
  · rintro ⟨h1, h2⟩
    have hk1 : ¬ (j < decUnaryAt m off v) := by
      rw [← decide_eq_false_iff_not, ← hb j hj]
      simpa using h1
    have hk2 : j ≤ decUnaryAt m off v := by
      rcases h2 with rfl | h2
      · omega
      · rw [hb (j - 1) (by omega)] at h2
        have := of_decide_eq_true h2
        omega
    omega

/-- El despacho sobre el contador de programa. -/
theorem pc_val_iff {L D : Nat} {v : Word} (h : rowOK L D v = true) {j : Nat} (hj : j < L + 1) :
    (decCfg L D v).pc = j ↔
      v.getD j false = false ∧ (j = 0 ∨ v.getD (j - 1) false = true) := by
  have hf := form_of_sat (rowOK_sat h)
  obtain ⟨p1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hf
  have := unary_val_iff (off := oPc L D) p1 hj
  simpa [decCfg, oPc] using this

end Riveros.Cx
