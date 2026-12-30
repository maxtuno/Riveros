import Riveros.ClauseShift

/-!
# P14.4 (etapa 4b-5, parte 2) — El Tseitin del paso, pegado entre filas

Las cláusulas de Tseitin de un circuito de aridad `m` viven en los índices `0..m-1`
(entradas) y `m..m+|gs|-1` (puertas). Si `m = cfgLen L D` y se desplazan `j * cfgLen L D`
posiciones, las entradas son **la fila `j`** y las puertas **la fila `j + 1`**: el pegado es
automático.

## Lo que se cierra

1. **Cota de literales del Tseitin** (`gateClauses_litsLt`, `tseitinGates_litsLt`), que es lo
   que permite desplazarlo.
2. **`tseitinGates_force`**: las cláusulas de las puertas fuerzan el valor de cada puerta.
3. **`agree_of_gateEqs`**: si dos vectores coinciden en las entradas y ambos satisfacen las
   ecuaciones de las puertas, coinciden en **todas** las variables (versión «dinámica» de
   `var_agree`).
4. **`rows_glue`**: satisfacer la CNF desplazada del paso en la fila `j` obliga a que la fila
   `j + 1` contenga exactamente los valores de las puertas sobre la fila `j`.
5. **`accept_row_pc`**: las cláusulas unitarias que fijan el contador de la última fila a
   `endPc` obligan a que `(decCfg (fila T)).pc = endPc`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Fuente: P14.4 etapa 4b-5
(plan `docs/PLAN_PRUEBAS_LEAN.md`).
-/

namespace Riveros.Cx

/-! ## 1. Trocear `readBits` -/

/-- `readBits` de `m + n` bits es la ventana de `m` bits seguida de la de `n` bits. -/
theorem readBits_split : (m n off : Nat) → (v : Word) →
    readBits (m + n) off v = readBits m off v ++ readBits n (off + m) v
  | 0, n, off, v => by
      rw [Nat.zero_add]
      show readBits n off v = [] ++ readBits n (off + 0) v
      rw [List.nil_append, show off + 0 = off from by omega]
  | m + 1, n, off, v => by
      rw [Nat.succ_add]
      show v.getD off false :: readBits (m + n) (off + 1) v
        = (v.getD off false :: readBits m (off + 1) v) ++ readBits n (off + (m + 1)) v
      rw [List.cons_append, readBits_split m n (off + 1) v]
      have he : off + 1 + m = off + (m + 1) := by omega
      rw [he]

/-! ## 2. Cota de literales del Tseitin -/

/-- Los literales de las cláusulas de una puerta están por debajo de `m + k + 1`. -/
theorem gateClauses_litsLt {m k : Nat} {g : Gate} (hwf : ∀ i ∈ g.refs, i < m + k) :
    CnfLitsLt (m + k + 1) (gateClauses m k g) := by
  intro C hC l hl
  cases g with
  | const b =>
      have hC' : C = [(m + k, b)] := by
        simpa [gateClauses] using hC
      subst hC'
      have hl' : l = (m + k, b) := by simpa using hl
      subst hl'
      omega
  | conj a b =>
      have ha := hwf a (by simp [Gate.refs])
      have hb := hwf b (by simp [Gate.refs])
      have hC' : C = [(m + k, false), (a, true)] ∨ C = [(m + k, false), (b, true)]
          ∨ C = [(m + k, true), (a, false), (b, false)] := by
        simpa [gateClauses] using hC
      rcases hC' with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
         rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  | disj a b =>
      have ha := hwf a (by simp [Gate.refs])
      have hb := hwf b (by simp [Gate.refs])
      have hC' : C = [(m + k, true), (a, false)] ∨ C = [(m + k, true), (b, false)]
          ∨ C = [(m + k, false), (a, true), (b, true)] := by
        simpa [gateClauses] using hC
      rcases hC' with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
         rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  | neg a =>
      have ha := hwf a (by simp [Gate.refs])
      have hC' : C = [(m + k, true), (a, true)] ∨ C = [(m + k, false), (a, false)] := by
        simpa [gateClauses] using hC
      rcases hC' with rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
         rcases hl with rfl | rfl | rfl | rfl <;> omega)

/-- La CNF de Tseitin de un circuito bien formado mira bits por debajo de `m + |gs|`. -/
theorem tseitinGates_litsLt {m : Nat} {gs : List Gate}
    (hwf : ∀ k (hk : k < gs.length), ∀ i ∈ (gs[k]'hk).refs, i < m + k) :
    CnfLitsLt (m + gs.length) (tseitinGates m gs) := by
  intro C hC l hl
  unfold tseitinGates at hC
  rcases List.mem_flatMap.mp hC with ⟨k, hk, hCk⟩
  rw [List.mem_range] at hk
  have hget : gs.getD k (Gate.const false) = gs[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  have h := gateClauses_litsLt (m := m) (k := k) (g := gs[k]'hk) (hwf k hk) C
    (by rwa [← hget]) l hl
  omega

/-! ## 3. Las cláusulas del Tseitin fuerzan las ecuaciones de las puertas -/

theorem tseitinGates_force {m : Nat} {gs : List Gate} {w : Word}
    (h : cnfSat (tseitinGates m gs) w = true) :
    ∀ k (hk : k < gs.length), w.getD (m + k) false
      = (gs[k]'hk).eval (fun i => w.getD i false) := by
  intro k hk
  have h1 : cnfSat (gateClauses m k (gs.getD k (Gate.const false))) w = true := by
    unfold tseitinGates at h
    rw [cnfSat_flatMap, List.all_eq_true] at h
    exact h k (List.mem_range.mpr hk)
  have hget : gs.getD k (Gate.const false) = gs[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  rw [hget] at h1
  exact gateClauses_force m k _ w h1

/-! ## 4. Dos vectores con las mismas entradas y las mismas ecuaciones coinciden -/

/-- **Acuerdo por ecuaciones**: si `w` coincide con `x` en las `m` entradas y satisface las
ecuaciones de las puertas, coincide con `vars x gs` en las `m + |gs|` variables. -/
theorem agree_of_gateEqs {m : Nat} {gs : List Gate} {x w : Word}
    (hx : x.length = m)
    (hwx : ∀ i, i < m → w.getD i false = x.getD i false)
    (hweq : ∀ k (hk : k < gs.length), w.getD (m + k) false
      = (gs[k]'hk).eval (fun i => w.getD i false))
    (hwf : ∀ k (hk : k < gs.length), ∀ i ∈ (gs[k]'hk).refs, i < m + k) :
    ∀ k, k ≤ gs.length → ∀ i, i < m + k → w.getD i false = (vars x gs).getD i false := by
  intro k
  induction k with
  | zero =>
      intro _ i hi
      have hi' : i < x.length := by omega
      rw [hwx i (by omega), ← vars_stable x gs i hi']
  | succ k ih =>
      intro hk i hi
      have hklt : k < gs.length := by omega
      by_cases hlt : i < m + k
      · exact ih (by omega) i hlt
      · have hie : i = m + k := by omega
        subst hie
        rw [hweq k hklt]
        have hrefs : ∀ i, i ∈ (gs[k]'hklt).refs → i < x.length + k := by
          intro i hi2; rw [hx]; exact hwf k hklt i hi2
        have hvg := vars_gate x gs hklt hrefs
        rw [hx] at hvg
        rw [hvg]
        apply Gate.eval_congr
        intro j hj
        exact ih (by omega) j (hwf k hklt j hj)

/-! ## 5. El pegado: la fila `j + 1` contiene los valores de las puertas sobre la fila `j` -/

/-- **El pegado entre filas**: si la CNF de Tseitin del circuito (aridad `cfgLen`) desplazada
`j * cfgLen` se satisface, la fila `j + 1` contiene exactamente los valores de las puertas
evaluadas sobre la fila `j`. -/
theorem rows_glue {L D j : Nat} {gs : List Gate} {v : Word}
    (hwf : ∀ k (hk : k < gs.length), ∀ i ∈ (gs[k]'hk).refs, i < cfgLen L D + k)
    (h : cnfSat (shiftCnf (j * cfgLen L D) (tseitinGates (cfgLen L D) gs)) v = true) :
    ∀ k (_hk : k < gs.length),
      v.getD ((j + 1) * cfgLen L D + k) false
        = (vars (rowAt L D j v) gs).getD (cfgLen L D + k) false := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Nat, δ = j * cfgLen L D := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Word, W = readBits (cfgLen L D + gs.length) δ v := ⟨_, rfl⟩
  have hsat : cnfSat (tseitinGates (cfgLen L D) gs) W = true := by
    rw [hW, ← cnfSatAt_eq_cnfSat_readBits (tseitinGates_litsLt hwf) δ v]
    rw [← cnfSat_shiftCnf, hδ]
    exact h
  have hweq := tseitinGates_force hsat
  have hlen : (rowAt L D j v).length = cfgLen L D := rowAt_length L D j v
  have hagree := agree_of_gateEqs (gs := gs) (x := rowAt L D j v) (w := W) hlen
    (by
      intro i hi
      rw [hW, readBits_getD_lt _ _ i v (by omega)]
      have hrow : (rowAt L D j v).getD i false = v.getD (j * cfgLen L D + i) false := by
        unfold rowAt; rw [readBits_getD_lt _ _ i v (by omega)]
      rw [hrow, ← hδ])
    (fun k hk => hweq k hk)
    (by intro k hk i hi; have h := hwf k hk i hi; omega)
    gs.length (Nat.le_refl _)
  intro k _hk
  have hpos : (j + 1) * cfgLen L D + k = δ + (cfgLen L D + k) := by
    rw [hδ, Nat.add_mul, Nat.one_mul]; omega
  rw [hpos]
  rw [← readBits_getD_lt (cfgLen L D + gs.length) δ (cfgLen L D + k) v (by omega), ← hW]
  exact hagree (cfgLen L D + k) (by omega)

/-! ## 6. La aceptación: el contador de la última fila -/

/-- Cláusulas que fijan el contador de la última fila a `endPc`. -/
def acceptClauses (L D T endPc : Nat) : Cnf :=
  wordClauses (T * cfgLen L D) (unary (L + 1) endPc)

/-- **La aceptación**: si las cláusulas de aceptación se satisfacen, el contador de la
fila `T` es `endPc`. -/
theorem accept_row_pc {L D T endPc : Nat} {v : Word}
    (h : cnfSat (acceptClauses L D T endPc) v = true) (hend : endPc ≤ L) :
    (decCfg L D (rowAt L D T v)).pc = endPc := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hbits : ∀ i, i < L + 1 →
      v.getD (T * cfgLen L D + i) false = decide (i < endPc) := by
    intro i hi
    have h1 := (wordClauses_sat (T * cfgLen L D) (unary (L + 1) endPc) v).mp h i
      (by rw [unary_length]; exact hi)
    rw [unary_getD hi] at h1
    exact h1
  have hrow : ∀ i, i < L + 1 → (rowAt L D T v).getD i false = decide (i < endPc) := by
    intro i hi
    unfold rowAt
    rw [readBits_getD_lt _ _ i v (by omega)]
    exact hbits i hi
  have hpc : (decCfg L D (rowAt L D T v)).pc = decUnaryAt (L + 1) 0 (rowAt L D T v) := rfl
  rw [hpc]
  rw [decUnaryAt_eq (off := 0) (k := endPc) (fun i hi => by
    rw [Nat.zero_add]; exact hrow i hi)]
  exact Nat.min_eq_right (by omega)

/-! ## 6bis. La CNF del tableau: todo junto -/

/-- **La CNF del tableau**: forma de cada fila, ecuaciones del paso entre filas consecutivas
(desplazadas), fila inicial forzada y aceptación. -/
def tableauCnf (L D T endPc : Nat) (gs : List Gate) (w0 : Word) : Cnf :=
  rowsCnf L D T
  ++ (List.range T).flatMap (fun j => shiftCnf (j * cfgLen L D) (tseitinGates (cfgLen L D) gs))
  ++ wordClauses 0 w0
  ++ acceptClauses L D T endPc

/-- **Lo que la CNF del tableau obliga**: (i) cada ventana es una fila válida; (ii) cada
fila `j+1` contiene los valores de las puertas sobre la fila `j`; (iii) la fila inicial es
válida; (iv) el contador de la última fila es `endPc`. -/
theorem tableau_rows {L D T endPc : Nat} {gs : List Gate} {w0 : Word} {v : Word}
    (hwf : ∀ k (hk : k < gs.length), ∀ i ∈ (gs[k]'hk).refs, i < cfgLen L D + k)
    (hend : endPc ≤ L) (hw0 : w0.length = cfgLen L D)
    (h : cnfSat (tableauCnf L D T endPc gs w0) v = true) :
    (∀ j, j < T + 1 → rowOK L D (rowAt L D j v) = true)
    ∧ (∀ j, j < T → ∀ k (_hk : k < gs.length),
        v.getD ((j + 1) * cfgLen L D + k) false
          = (vars (rowAt L D j v) gs).getD (cfgLen L D + k) false)
    ∧ rowOK L D w0 = true
    ∧ (decCfg L D (rowAt L D T v)).pc = endPc := by
  unfold tableauCnf at h
  rw [cnfSat_append, Bool.and_eq_true] at h
  obtain ⟨h1, hacc⟩ := h
  rw [cnfSat_append, Bool.and_eq_true] at h1
  obtain ⟨h2, hinit⟩ := h1
  rw [cnfSat_append, Bool.and_eq_true] at h2
  obtain ⟨hrows, hstep⟩ := h2
  refine ⟨cnfSat_rowsCnf.mp hrows, ?_,
    rowOK_of_wordClauses (cnfSat_rowsCnf.mpr (cnfSat_rowsCnf.mp hrows)) hw0 hinit,
    accept_row_pc hacc hend⟩
  intro j hj k hk
  rw [cnfSat_flatMap, List.all_eq_true] at hstep
  exact rows_glue hwf (hstep j (List.mem_range.mpr hj)) k hk

/-! ## 7. No vacuidad: instancias sobre la fila de juguete -/

/-- `readBits_split` sobre un trozo concreto. -/
example : readBits (2 + 2) 0 [true, false, true, true]
    = readBits 2 0 [true, false, true, true]
      ++ readBits 2 2 [true, false, true, true] :=
  readBits_split 2 2 0 [true, false, true, true]

/-- **Instancia de la aceptación**: con `L = 2`, `T = 1` y `endPc = 1`, las cláusulas de
aceptación satisfechas por la fila de juguete repetida dan `pc = 1` en la última fila. -/
example : (decCfg 2 1 (rowAt 2 1 1
      ((encCfg 2 1 exCfg) ++ (encCfg 2 1 exCfg)))).pc = 1 := by
  have hlen : (encCfg 2 1 exCfg).length = 32 := by rw [encCfg_length]; decide
  have hcfg : cfgLen 2 1 = 32 := by decide
  refine accept_row_pc (v := (encCfg 2 1 exCfg) ++ (encCfg 2 1 exCfg)) ?_ (by decide)
  apply (wordClauses_sat _ _ _).mpr
  intro i hi
  rw [unary_length] at hi
  rw [unary_getD hi]
  rw [getD_append_right _ _ (by omega)]
  rw [show 1 * cfgLen 2 1 + i - (encCfg 2 1 exCfg).length = i from by rw [hlen, hcfg]; omega]
  have hpc : (encCfg 2 1 exCfg).getD i false = decide (i < 1) := by
    rw [encCfg_pc (c := exCfg) hi]
    rfl
  exact hpc

end Riveros.Cx
