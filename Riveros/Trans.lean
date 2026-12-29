import Riveros.Builder

/-!
# P14.4 (etapa 4b-1) — Despacho por contador de programa y rama `jmp`

La fila del tableau se lee como configuración (`decCfg`). Como el contador va en
**unario**, «`pc = j`» es una condición de **dos bits** (lema `unary_val_iff` de
`Tableau.lean`):

$$\mathrm{isPc}\;j\;v \;=\; \neg v_j \wedge \bigl(j = 0 \vee v_{j-1}\bigr)$$

Este módulo da:

1. `isUnary` / `isPc` como fórmulas sobre los bits y su equivalencia con la lectura de
   la configuración: **`isPc_iff_pc`**;
2. `encBit_pc_free`: fuera del campo `pc`, el bit codificado no depende de `pc`;
3. `pcBlock L t` (bloque de `L+1` constantes que fija `pc := t`) y su especificación
   `gateSpec_pcBlock` / `pcBlock_getD`;
4. **`jmp_row`**: la rama `jmp t` a nivel de fila — la fila de salida es
   `encCfg` de la configuración con el contador puesto a `t`;
5. `absorb_row`: si `pc = endPc` no se necesitan puertas (`vars x [] = x`).

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Las ramas restantes
(`doOp`, `br`, `enter`, `enterB`, `loopStep`) y la OR disjunta que las combina son la
etapa 4b-2.
-/

namespace Riveros.Cx

/-! ## 1. El predicado de despacho sobre los bits de la fila -/

/-- «El campo unario que empieza en `off` vale `j`», como fórmula sobre los bits. -/
def isUnary (off j : Nat) (v : Word) : Bool :=
  !v.getD (off + j) false && (decide (j = 0) || v.getD (off + (j - 1)) false)

theorem isUnary_iff {m off j : Nat} {v : Word} (hpref : prefUnit m off v) (hj : j < m) :
    isUnary off j v = true ↔ decUnaryAt m off v = j := by
  rw [unary_val_iff hpref hj]
  unfold isUnary
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    have h1 : v.getD (off + j) false = false := by
      cases hv : v.getD (off + j) false <;> simp_all
    refine ⟨h1, ?_⟩
    rw [Bool.or_eq_true] at h
    rcases h.2 with h2 | h2
    · exact Or.inl (of_decide_eq_true h2)
    · exact Or.inr h2
  · intro h
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · cases hv : v.getD (off + j) false <;> simp_all
    · rw [Bool.or_eq_true]
      rcases h.2 with h2 | h2
      · exact Or.inl (decide_eq_true h2)
      · exact Or.inr h2

/-- `isPc L D j v`: el contador de programa de la fila `v` vale `j`. -/
def isPc (L D j : Nat) (v : Word) : Bool := isUnary (oPc L D) j v

/-- **El despacho es local**: `isPc j` coincide con la lectura del contador. -/
theorem isPc_iff_pc {L D : Nat} {v : Word} (h : rowOK L D v = true) {j : Nat}
    (hj : j < L + 1) :
    isPc L D j v = true ↔ (decCfg L D v).pc = j := by
  have hf := form_of_sat (rowOK_sat h)
  obtain ⟨p1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hf
  exact isUnary_iff (off := oPc L D) p1 hj

/-! ## 2. Fuera del campo `pc`, el bit no depende del contador -/

/-- El bit `i` de la codificación, para `i` fuera del campo `pc`, no depende de `pc`. -/
theorem encBit_pc_free {L D : Nat} {c c' : Cfg} (hcs : c.cs = c'.cs) (hst : c.st = c'.st)
    {i : Nat} (hi : oCsN L D ≤ i) : encBit L D c i = encBit L D c' i := by
  cases c with | mk pc cs st =>
  cases c' with | mk pc' cs' st' =>
  simp only at hcs hst
  subst hcs
  subst hst
  unfold encBit
  rw [ite_eq_right (by omega : ¬ i < oCsN L D),
    ite_eq_right (by omega : ¬ i < oCsN L D)]

/-! ## 3. El bloque `pc := t` -/

/-- Bloque de `L+1` puertas constantes que codifican el unario `pc := t`. -/
def pcBlock (L t : Nat) : List Gate :=
  (List.range (L + 1)).map (fun i => Gate.const (decide (i < t)))

theorem pcBlock_length (L t : Nat) : (pcBlock L t).length = L + 1 := by
  simp [pcBlock]

/-- Las puertas constantes conservan el invariante. -/
theorem gateSpec_pcBlock (x : Word) (L t : Nat) : GateSpec x (pcBlock L t) := by
  have hgen : ∀ n : Nat, GateSpec x ((List.range n).map (fun i => Gate.const (decide (i < t)))) := by
    intro n
    induction n with
    | zero => simpa using gateSpec_nil x
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        exact gateSpec_const _ ih
  exact hgen (L + 1)

/-- `getD` de la `k`-ésima puerta del bloque. -/
theorem pcBlock_getD_aux (L t : Nat) {k : Nat} (hk : k < L + 1) :
    (pcBlock L t).getD k (Gate.const false) = Gate.const (decide (k < t)) := by
  unfold pcBlock
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

/-- El valor de la `k`-ésima constante del bloque. -/
theorem pcBlock_getD (x : Word) (L t : Nat) {k : Nat} (hk : k < L + 1) :
    (vars x (pcBlock L t)).getD (x.length + k) false = decide (k < t) := by
  have hspec := gateSpec_pcBlock x L t
  have hk' : k < (pcBlock L t).length := by rwa [pcBlock_length]
  have h1 := hspec.1 k hk'
  rw [h1]
  have hget : (pcBlock L t)[k]'hk' = Gate.const (decide (k < t)) := by
    have h2 := pcBlock_getD_aux L t hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] at h2
    simpa using h2
  rw [hget]
  rfl

/-! ## 4. La rama `jmp t` a nivel de fila -/

/-- **Rama `jmp t`**: el bloque `pc := t` seguido de las copias de los demás campos
produce la fila de la configuración con el contador puesto a `t`. -/
theorem jmp_row (x : Word) (L D t : Nat) (h : rowOK L D x = true) (_ht : t ≤ L)
    {i : Nat} (hi : i < cfgLen L D) :
    (vars x (pcBlock L t)).getD
        (if i < L + 1 then x.length + i else i) false
      = (encCfg L D ⟨t, (decCfg L D x).cs, (decCfg L D x).st⟩).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length h
  have hx : encCfg L D (decCfg L D x) = x := encCfg_decCfg h
  by_cases h1 : i < L + 1
  · rw [ite_eq_left h1, pcBlock_getD x L t h1]
    have hbit : encBit L D ⟨t, (decCfg L D x).cs, (decCfg L D x).st⟩ i = decide (i < t) := by
      unfold encBit
      rw [ite_eq_left (by unfold oCsN; omega : i < oCsN L D)]
      exact unary_getD (m := L + 1) (k := t) (i := i) h1
    rw [← hbit, ← encCfg_getD hi]
  · rw [ite_eq_right h1, vars_stable x (pcBlock L t) i (by rw [hlen]; exact hi)]
    have hcongr := encBit_pc_free (L := L) (D := D)
      (c := ⟨t, (decCfg L D x).cs, (decCfg L D x).st⟩) (c' := decCfg L D x) rfl rfl
      (i := i) (by unfold oCsN; omega)
    rw [encCfg_getD hi, hcongr]
    rw [← encCfg_getD (c := decCfg L D x) hi]
    rw [hx]

/-! ## 5. Caso absorbido: `pc = endPc` no necesita puertas -/

/-- Con `pc = endPc`, la fila se repite: el bloque vacío y las salidas de identidad. -/
theorem absorb_row (x : Word) : (vars x []).getD i false = x.getD i false := rfl

/-- `isPc endPc` es exactamente la condición de absorción. -/
theorem absorb_iff {L D : Nat} {v : Word} (h : rowOK L D v = true) {endPc : Nat}
    (he : endPc < L + 1) :
    isPc L D endPc v = true ↔ (decCfg L D v).pc = endPc :=
  isPc_iff_pc h he

/-! ## 6. Ejemplos -/

/-- Sobre la fila de juguete el contador vale 1 (`exCfg.pc = 1`). -/
example : (decCfg 2 1 (encCfg 2 1 exCfg)).pc = 1 := by decide

example : isPc 2 1 1 (encCfg 2 1 exCfg) = true := by decide

example : isPc 2 1 0 (encCfg 2 1 exCfg) = false := by decide

end Riveros.Cx
