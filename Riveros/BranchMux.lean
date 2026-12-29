import Riveros.Branch

/-!
# P14.4 (etapa 4b-4, trancha 2) — Las ramas con lectura a posición variable

La trancha 1 (`Branch.lean`) cerró las ramas doOp que sólo mueven el contador y los
registros de un bit, con la asignación construida bit a bit **sobre la fila**. Esta
trancha cierra las ramas que además **leen un bit a posición variable** (input[read],
wit[wread]): el valor leído no es un bit de la fila sino la salida de un **mux**
(`Mux.lean`, `muxGates_val`).

## Cómo se ensambla

La rama es `gs ++ readGates ++ asignación`: primero el bloque de lectura, que deja el bit
leído en la variable `readVar`; luego la asignación de la fila siguiente, que puede
referirse a `readVar`. Para eso hacía falta la versión general de `asgGates_spec`, con la
evaluación tomada sobre **la base** y no sobre la fila.

## Secciones

1. **Evaluación sobre una asignación de bits**: `BVal.evalF`, `BVal.evalF_gate`,
   `BVal.eval_eq_evalF` y **`BVal.evalF_vars`** (si las referencias son bits de la fila,
   evaluar sobre `vars x gs` es evaluar sobre la fila).
2. **`asgGates_spec_at`**: con `GateSpec x gs` y referencias dentro de `x.length + gs.length`,
   el bloque conserva el invariante y su variable `x.length + gs.length + i` vale
   `(f i).evalF` sobre `vars x gs`. Generaliza `asgGates_spec` (trancha 1).
3. **La asignación general de una rama**: `asgRegion L D ff fc` (contador +1, banderas
   ff, read fc, resto identidad), con `asgRegion_pc/fl/rd/rest`, y **`branch_at`**:
   el teorema genérico de rama sobre una base arbitraria.
4. **El bloque de lectura**: el mux con m = L+1 selectores devuelve x[bo + read], pero
   la cinta tiene L bits de contenido y read = L es un caso **real** de una fila
   válida (`topZero` sólo prohíbe read = L+1). La máscara read < L ⟺ ¬bit_{off+L-1}
   (una puerta neg y una conj) corrige ese caso: **`readGates1_val`** da la máscara y
   **`readGates_val`** el valor (x[bo+read] si read < L, false si read = L), que es
   exactamente `cinta.getD read`. Lemas: `readGates1_length`, `readGates_length`, `off_eqs`.
5. **Lectura de la fila**: `rowInpGetD`, `rowWitGetD`, `rowAuxGetD`, `inpGetD_ge`,
   `witGetD_ge`, `auxGetD_ge`, **`readInp_val`** (el bloque de lectura sobre read vale
   `input.getD read`) y **`readWit_val`** (sobre wread, vale `wit.getD wread`).
6. **Zonas que no cambian**: `rowBit_encCfg`, `rowFlag_bit`, `rowRd_encCfg`,
   `flagsList_getD_12/02/01`, `rowRd_shift` (`read + 1`).
7. **Las siete ramas cerradas** (forma `GateSpec … ∧ ∀ i < cfgLen, (bit i) = encBit L D
   (stepI …) i`): `branch_readBitToOut`, `branch_readBitToFlag`, `branch_witBitToFlag`,
   `branch_orReadNext` (out := out || input[read], read := read+1),
   `branch_orAccWitBit`, `branch_orAccNotWitBit` (con **una puerta extra** `Gate.neg`:
   acc ∨ ¬b no es una sola puerta) y `branch_auxHeadToOut` (sin mux: lee la posición fija
   aux[0]). Dos ejemplos finales sobre la fila de juguete: no vacuidad.

Todas las ramas piden `1 ≤ L` (el campo de contenido debe ser no vacío).

Pendiente (trancha 3): las ramas que **escriben** en las cintas (push, pop,
readBitPush, readBitNext, clearAux, inputToAux, swapInAux, clearWit,
witPrependOut) y las de control (br, enter, enterB, loopStep), más el
constructor de CNF, la corrección global y el ensamblaje.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## 1. Evaluación de un `BVal` sobre una asignación de bits -/

/-- Evaluación de un `BVal` sobre una asignación de bits arbitraria. -/
def BVal.evalF (v : Nat → Bool) : BVal → Bool
  | cst b => b
  | bit i => v i
  | negB i => !v i
  | andB i j => v i && v j
  | orB i j => v i || v j

/-- La puerta de un `BVal` evalúa a su valor. -/
theorem BVal.evalF_gate (v : Nat → Bool) (b : BVal) : b.gate.eval v = b.evalF v := by
  cases b <;> simp [BVal.gate, Gate.eval, BVal.evalF]

/-- `BVal.eval` es la evaluación sobre los bits de la fila. -/
theorem BVal.eval_eq_evalF (x : Word) (b : BVal) :
    b.eval x = b.evalF (fun i => x.getD i false) := by
  cases b <;> simp [BVal.eval, BVal.evalF, Bool.and_self]

/-- **Estabilidad**: si las referencias de `b` son bits de la fila, evaluar `b` sobre
`vars x gs` es lo mismo que evaluarlo sobre `x`. -/
theorem BVal.evalF_vars (x : Word) (gs : List Gate) (b : BVal) (h : b.bound < x.length) :
    b.evalF (fun k => (vars x gs).getD k false) = b.eval x := by
  rw [← BVal.evalF_gate (fun k => (vars x gs).getD k false) b, BVal.eval_eq_evalF x b,
    ← BVal.evalF_gate (fun i => x.getD i false) b]
  apply Gate.eval_congr
  intro k hk
  have hle := BVal.refs_le hk
  exact vars_stable x gs k (by omega)

/-! ## 2. El bloque de asignación sobre una base arbitraria -/

/-- **El bloque de asignación sobre una base**: si `GateSpec x gs` y las referencias de
`f i` están dentro de `x.length + gs.length`, el bloque conserva el invariante y su
variable `x.length + gs.length + i` vale `(f i).evalF` sobre `vars x gs`. -/
theorem asgGates_spec_at (x : Word) (gs : List Gate) (hgs : GateSpec x gs) :
    ∀ (n : Nat) (f : Nat → BVal),
      (∀ i, i < n → ∀ k, k ∈ (f i).gate.refs → k < x.length + gs.length) →
      GateSpec x (gs ++ asgGates n f)
      ∧ ∀ i, (hi : i < n) →
          (vars x (gs ++ asgGates n f)).getD (x.length + gs.length + i) false
            = (f i).evalF (fun k => (vars x gs).getD k false) := by
  intro n
  induction n with
  | zero =>
      intro f _
      refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      simpa [asgGates] using hgs
  | succ n ih =>
      intro f hfit
      obtain ⟨hspec, hval⟩ := ih f (fun i hi => hfit i (by omega))
      rw [asgGates_succ]
      have hassoc : gs ++ (asgGates n f ++ [(f n).gate])
          = (gs ++ asgGates n f) ++ [(f n).gate] := (List.append_assoc _ _ _).symm
      rw [hassoc]
      have hlen : (x.length + (gs ++ asgGates n f).length) = x.length + gs.length + n := by
        rw [List.length_append, asgGates_length]; omega
      have hspec2 : GateSpec x ((gs ++ asgGates n f) ++ [(f n).gate]) := by
        refine ⟨gateOK_extend hspec.1 hspec.2 ?_, gateWFList_extend hspec.2 ?_⟩
        · intro k hk
          have h1 := hfit n (Nat.lt_succ_self n) k hk
          omega
        · intro k hk
          have h1 := hfit n (Nat.lt_succ_self n) k hk
          omega
      refine ⟨hspec2, fun i hi => ?_⟩
      by_cases hlt : i < n
      · have hidx : x.length + gs.length + i < x.length + (gs ++ asgGates n f).length := by
          rw [List.length_append, asgGates_length]; omega
        rw [getD_vars_append_single x (gs ++ asgGates n f) (f n).gate hidx]
        exact hval i hlt
      · have he : n = i := by omega
        subst he
        have hnew := getD_vars_append_single_new x (gs ++ asgGates n f) (f n).gate
        rw [hlen] at hnew
        rw [hnew, ← BVal.evalF_gate (fun k => (vars x gs).getD k false) (f n)]
        apply Gate.eval_congr
        intro k hk
        have hk' : k < (vars x gs).length := by
          rw [vars_length]; exact hfit n (Nat.lt_succ_self n) k hk
        exact vars_append_getD x gs (asgGates n f) k hk'

/-! ## 3. La asignación general de una rama `doOp` -/

/-- Asignación general de una rama `doOp`: contador +1, la zona de banderas `[oFl, oInp)`
según `ff`, la zona de `read` `[oRd, oWrd)` según `fc`, y el resto identidad. -/
def asgRegion (L D : Nat) (ff fc : Nat → BVal) (i : Nat) : BVal :=
  if i < L + 1 then pcSuccBit i
  else if oFl L D ≤ i ∧ i < oInp L D then ff i
  else if oRd L D ≤ i ∧ i < oWrd L D then fc i
  else BVal.bit i

theorem asgRegion_pc {L D : Nat} (ff fc : Nat → BVal) {i : Nat} (h : i < L + 1) :
    asgRegion L D ff fc i = pcSuccBit i := by
  unfold asgRegion; rw [ite_eq_left h]

theorem asgRegion_fl {L D : Nat} (ff fc : Nat → BVal) {i : Nat} (h1 : oFl L D ≤ i)
    (h2 : i < oInp L D) : asgRegion L D ff fc i = ff i := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgRegion
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_left ⟨h1, h2⟩]

theorem asgRegion_rd {L D : Nat} (ff fc : Nat → BVal) {i : Nat} (h1 : oRd L D ≤ i)
    (h2 : i < oWrd L D) (hn : ¬ (oFl L D ≤ i ∧ i < oInp L D)) :
    asgRegion L D ff fc i = fc i := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgRegion
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_right hn, ite_eq_left ⟨h1, h2⟩]

theorem asgRegion_rest {L D : Nat} (ff fc : Nat → BVal) {i : Nat} (h1 : ¬ i < L + 1)
    (h2 : ¬ (oFl L D ≤ i ∧ i < oInp L D)) (h3 : ¬ (oRd L D ≤ i ∧ i < oWrd L D)) :
    asgRegion L D ff fc i = BVal.bit i := by
  unfold asgRegion; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- Cota del `BVal` de `pc+1`. -/
theorem pcSuccBit_boundget (i : Nat) : (pcSuccBit i).bound ≤ i := by
  unfold pcSuccBit
  by_cases h0 : i = 0
  · rw [ite_eq_left h0]; simp [BVal.bound]
  · rw [ite_eq_right h0]; show i - 1 ≤ i; omega

/-- **Rama genérica sobre una base arbitraria**: si `c0` es la configuración siguiente,
`ff` da los bits de las banderas, `fc` los de `read`, y el resto de los campos coincide,
el bloque calcula `encCfg c0`. -/
theorem branch_at (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) (c0 : Cfg) (ff fc : Nat → BVal)
    (hfit : ∀ i, i < cfgLen L D →
      ∀ k, k ∈ (asgRegion L D ff fc i).gate.refs → k < x.length + gs.length)
    (hpc : c0.pc = (decCfg L D x).pc + 1)
    (hcs : c0.cs = (decCfg L D x).cs)
    (hwrd : c0.st.wread = (decCfg L D x).st.wread)
    (htape : c0.st.input = (decCfg L D x).st.input ∧ c0.st.wit = (decCfg L D x).st.wit
      ∧ c0.st.aux = (decCfg L D x).st.aux)
    (hff : ∀ i, oFl L D ≤ i → i < oInp L D →
      (ff i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false)
    (hfc : ∀ i, oRd L D ≤ i → i < oWrd L D →
      (fc i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false) :
    GateSpec x (gs ++ asgGates (cfgLen L D) (asgRegion L D ff fc))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D) (asgRegion L D ff fc))).getD
            (x.length + gs.length + i) false
          = encBit L D c0 i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  have hInp : oInp L D = oFl L D + 3 := rfl
  obtain ⟨hp1, hp2, hc1, hc2, hcells, hr1, hr2, hw1, hw2, hi1, hi2, hipad, ht1, ht2, htpad,
    ha1, ha2, hapad, htc⟩ := form_of_sat (rowOK_sat hrow)
  obtain ⟨hspec, hval⟩ := asgGates_spec_at x gs hgs (cfgLen L D) (asgRegion L D ff fc)
    (fun i hi k hk => hfit i hi k hk)
  refine ⟨hspec, fun i hi => ?_⟩
  rw [hval i hi, ← encCfg_getD (c := c0) hi]
  by_cases h1 : i < L + 1
  · have hL1 : oCsN L D = L + 1 := rfl
    have hle : L + 1 ≤ cfgLen L D := by omega
    rw [asgRegion_pc ff fc h1,
      BVal.evalF_vars x gs (pcSuccBit i) (by
        have := pcSuccBit_boundget i; omega),
      pcSuccBit_eval hp1 h1, encCfg_pc (c := c0) h1, hpc]
  · by_cases h2 : oFl L D ≤ i ∧ i < oInp L D
    · rw [asgRegion_fl ff fc h2.1 h2.2]; exact hff i h2.1 h2.2
    · by_cases h3 : oRd L D ≤ i ∧ i < oWrd L D
      · rw [asgRegion_rd ff fc h3.1 h3.2 h2]; exact hfc i h3.1 h3.2
      · rw [asgRegion_rest ff fc h1 h2 h3]
        show (vars x gs).getD i false = _
        rw [vars_stable x gs i (by omega : i < x.length), rowGetD hrow i]
        by_cases h4 : i < oRd L D
        · have hlo : oCsN L D ≤ i := by rw [show oCsN L D = L + 1 from rfl]; omega
          exact encCfg_stable_cs (i := i) (c := decCfg L D x) (c' := c0) hcs.symm hlo h4
        · by_cases h5 : i < oFl L D
          · have hlo : oWrd L D ≤ i := by omega
            exact encCfg_stable_wrd (i := i) (c := decCfg L D x) (c' := c0) hwrd.symm
              hlo h5
          · have hlo : oInp L D ≤ i := by omega
            exact encCfg_stable_tape (i := i) (c := decCfg L D x) (c' := c0)
              htape.1.symm htape.2.1.symm htape.2.2.symm hlo hi

/-! ## 4. El bloque de lectura: mux + máscara de rango

`muxGates` con `m = L+1` selectores devuelve `x[bo + read]`. Pero la cinta tiene `L` bits
de contenido: cuando `read = L` (un caso **real** en una fila válida: `topZero` sólo
prohíbe `read = L+1`), el índice `bo + L` cae fuera de la cinta. La lectura semántica
`input.getD L` es `false` (la cinta tiene longitud `≤ L`). La máscara
`read < L ⟺ ¬bit_{off+L-1}` corrige exactamente ese caso: una puerta `neg` y una `conj`.
-/

/-- Las ecuaciones de los offsets (`rfl`: son definiciones). `omega` los trata como
átomos, así que hay que dárselos explícitamente. -/
theorem off_eqs (L D : Nat) :
    oCsN L D = L + 1 ∧ oCs L D = oCsN L D + (D + 1) ∧ oRd L D = oCs L D + D * (L + 1)
    ∧ oWrd L D = oRd L D + (L + 1) ∧ oFl L D = oWrd L D + (L + 1)
    ∧ oInp L D = oFl L D + 3 ∧ oWit L D = oInp L D + ((L + 1) + L)
    ∧ oAux L D = oWit L D + ((L + 1) + L) ∧ cfgLen L D = oAux L D + ((L + 1) + L) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- El mux seguido de la negación de la última posición del campo selector. -/
def readGates1 (L off bo B : Nat) : List Gate :=
  muxGates B (L + 1) off bo ++ [Gate.neg (off + (L - 1))]

theorem readGates1_length (L off bo B : Nat) (hL : 1 ≤ L) :
    (readGates1 L off bo B).length = 4 * (L + 1) := by
  unfold readGates1
  rw [List.length_append, muxGates_length B (L + 1) off bo (by omega), List.length_singleton]
  omega

/-- Variable del bit leído (última del bloque). -/
def readVar (L B : Nat) : Nat := B + 4 * (L + 1)

/-- Bloque de lectura completo: `readGates1` y la conjunción que enmascara. -/
def readGates (L off bo B : Nat) : List Gate :=
  readGates1 L off bo B ++ [Gate.conj (B + (4 * (L + 1) - 2)) (B + (4 * (L + 1) - 1))]

theorem readGates_length (L off bo B : Nat) (hL : 1 ≤ L) :
    (readGates L off bo B).length = 4 * (L + 1) + 1 := by
  unfold readGates
  rw [List.length_append, readGates1_length L off bo B (by omega), List.length_singleton]

/-- **La máscara de rango**: la negación de la posición `L-1` del campo selector vale
`read < L`. -/
theorem readGates1_val (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L : Nat) (hL : 1 ≤ L)
    (off bo : Nat) (hpref : prefUnit (L + 1) off x) (htop : topZero (L + 1) off x)
    (hbo : bo + (L + 1) ≤ x.length) (hoff : off < x.length + gs.length)
    (hrm : off + (L + 1) ≤ x.length) :
    GateSpec x (gs ++ readGates1 L off bo (x.length + gs.length))
    ∧ (vars x (gs ++ readGates1 L off bo (x.length + gs.length))).getD
        (x.length + gs.length + (4 * (L + 1) - 1)) false
      = decide (decUnaryAt (L + 1) off x < L) := by
  have hm := muxGates_val x gs hgs.2 (L + 1) off bo (x.length + gs.length) rfl hoff hrm hbo
    hpref htop (by omega : 1 ≤ L + 1)
  have hwf : GateWFList x (gs ++ muxGates (x.length + gs.length) (L + 1) off bo) := hm.1
  have hsp : GateSpec x (gs ++ muxGates (x.length + gs.length) (L + 1) off bo) :=
    ⟨gateOK_of_wfList x _ hwf, hwf⟩
  have hmlen : (muxGates (x.length + gs.length) (L + 1) off bo).length = 4 * (L + 1) - 1 :=
    muxGates_length (x.length + gs.length) (L + 1) off bo (by omega)
  have hsp1 : GateSpec x ((gs ++ muxGates (x.length + gs.length) (L + 1) off bo)
      ++ [Gate.neg (off + (L - 1))]) := by
    refine gateSpec_neg hsp ?_
    rw [List.length_append, hmlen]
    omega
  refine ⟨?_, ?_⟩
  · rw [readGates1, ← List.append_assoc]; exact hsp1
  · rw [readGates1, ← List.append_assoc]
    have hnew := getD_vars_append_single_new x
      (gs ++ muxGates (x.length + gs.length) (L + 1) off bo) (Gate.neg (off + (L - 1)))
    rw [List.length_append, hmlen] at hnew
    have hidx : x.length + gs.length + (4 * (L + 1) - 1)
        = x.length + (gs.length + (4 * (L + 1) - 1)) := by omega
    rw [hidx, hnew]
    have hneg : Gate.eval (fun i => (vars x (gs ++ muxGates (x.length + gs.length) (L + 1) off bo)).getD i false)
        (Gate.neg (off + (L - 1)))
        = !((vars x (gs ++ muxGates (x.length + gs.length) (L + 1) off bo)).getD
            (off + (L - 1)) false) := rfl
    rw [hneg]
    rw [vars_stable x _ (off + (L - 1)) (by omega : off + (L - 1) < x.length),
      bits_of_pref (L + 1) off x hpref (L - 1) (by omega : L - 1 < L + 1)]
    have hle : decUnaryAt (L + 1) off x ≤ L :=
      decUnaryAt_le_of_top (off := off) (v := x) (by omega : 1 ≤ L + 1) hpref htop
    by_cases hc : decUnaryAt (L + 1) off x < L
    · rw [decide_eq_true hc, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false hc, decide_eq_true (by omega)]
      rfl

/-- **El valor del bloque de lectura**: el bit de la fila en `bo + read` si `read < L`, y
`false` si `read = L` (que es lo que la cinta devuelve por estar rellena a ceros). -/
theorem readGates_val (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L : Nat) (hL : 1 ≤ L)
    (off bo : Nat) (hpref : prefUnit (L + 1) off x) (htop : topZero (L + 1) off x)
    (hbo : bo + (L + 1) ≤ x.length) (hoff : off < x.length + gs.length)
    (hrm : off + (L + 1) ≤ x.length) :
    GateSpec x (gs ++ readGates L off bo (x.length + gs.length))
    ∧ (vars x (gs ++ readGates L off bo (x.length + gs.length))).getD
        (readVar L (x.length + gs.length)) false
      = (if decUnaryAt (L + 1) off x < L
          then x.getD (bo + decUnaryAt (L + 1) off x) false else false) := by
  have h1 := readGates1_val x gs hgs L hL off bo hpref htop hbo hoff hrm
  have hlen1 : (readGates1 L off bo (x.length + gs.length)).length = 4 * (L + 1) :=
    readGates1_length L off bo (x.length + gs.length) (by omega)
  have hm := muxGates_val x gs hgs.2 (L + 1) off bo (x.length + gs.length) rfl hoff hrm hbo
    hpref htop (by omega : 1 ≤ L + 1)
  have hmlen : (muxGates (x.length + gs.length) (L + 1) off bo).length = 4 * (L + 1) - 1 :=
    muxGates_length (x.length + gs.length) (L + 1) off bo (by omega)
  have hsp2 : GateSpec x ((gs ++ readGates1 L off bo (x.length + gs.length))
      ++ [Gate.conj (x.length + gs.length + (4 * (L + 1) - 2))
          (x.length + gs.length + (4 * (L + 1) - 1))]) := by
    refine gateSpec_conj h1.1 ?_ ?_
    · rw [List.length_append, hlen1]; omega
    · rw [List.length_append, hlen1]; omega
  refine ⟨?_, ?_⟩
  · rw [readGates, ← List.append_assoc]; exact hsp2
  · rw [readGates, ← List.append_assoc, readVar]
    have hnew := getD_vars_append_single_new x (gs ++ readGates1 L off bo (x.length + gs.length))
      (Gate.conj (x.length + gs.length + (4 * (L + 1) - 2))
        (x.length + gs.length + (4 * (L + 1) - 1)))
    rw [List.length_append, hlen1] at hnew
    have hidx : x.length + gs.length + 4 * (L + 1) = x.length + (gs.length + 4 * (L + 1)) := by
      omega
    rw [hidx, hnew]
    have hv1 : (vars x (gs ++ readGates1 L off bo (x.length + gs.length))).getD
        (x.length + gs.length + (4 * (L + 1) - 2)) false
        = x.getD (bo + decUnaryAt (L + 1) off x) false := by
      rw [readGates1, ← List.append_assoc]
      refine (getD_vars_append_blk x (gs ++ muxGates (x.length + gs.length) (L + 1) off bo)
        [Gate.neg (off + (L - 1))] ?_).trans hm.2
      rw [vars_length, List.length_append, hmlen]
      omega
    have hv2 : (vars x (gs ++ readGates1 L off bo (x.length + gs.length))).getD
        (x.length + gs.length + (4 * (L + 1) - 1)) false
        = decide (decUnaryAt (L + 1) off x < L) := h1.2
    show ((vars x (gs ++ readGates1 L off bo (x.length + gs.length))).getD
        (x.length + gs.length + (4 * (L + 1) - 2)) false
      && (vars x (gs ++ readGates1 L off bo (x.length + gs.length))).getD
        (x.length + gs.length + (4 * (L + 1) - 1)) false) = _
    rw [hv1, hv2]
    have hle : decUnaryAt (L + 1) off x ≤ L :=
      decUnaryAt_le_of_top (off := off) (v := x) (by omega : 1 ≤ L + 1) hpref htop
    by_cases hc : decUnaryAt (L + 1) off x < L
    · rw [ite_eq_left hc, decide_eq_true hc]; exact Bool.and_true _
    · rw [ite_eq_right hc, decide_eq_false hc]; exact Bool.and_false _

/-! ## 5. Lectura de una cinta de la fila -/

/-- El bit de la fila en el contenido de `input` (posición `r < L`) es el bit de la cinta. -/
theorem rowInpGetD {L D : Nat} {x : Word} (hrow : rowOK L D x = true) {r : Nat} (hr : r < L) :
    x.getD (oInp L D + (L + 1) + r) false = (decCfg L D x).st.input.getD r false := by
  rw [rowGetD hrow]
  exact encCfg_inp_bit hr

theorem rowWitGetD {L D : Nat} {x : Word} (hrow : rowOK L D x = true) {r : Nat} (hr : r < L) :
    x.getD (oWit L D + (L + 1) + r) false = (decCfg L D x).st.wit.getD r false := by
  rw [rowGetD hrow]
  exact encCfg_wit_bit hr

theorem rowAuxGetD {L D : Nat} {x : Word} (hrow : rowOK L D x = true) {r : Nat} (hr : r < L) :
    x.getD (oAux L D + (L + 1) + r) false = (decCfg L D x).st.aux.getD r false := by
  rw [rowGetD hrow]
  exact encCfg_aux_bit hr

theorem inpGetD_ge {L D : Nat} {x : Word} (hrow : rowOK L D x = true) {r : Nat} (hr : L ≤ r) :
    (decCfg L D x).st.input.getD r false = false := by
  obtain ⟨_, _, _, _, _, hinp, _, _⟩ := wf_decCfg hrow
  exact getD_of_length_le (by omega)

theorem witGetD_ge {L D : Nat} {x : Word} (hrow : rowOK L D x = true) {r : Nat} (hr : L ≤ r) :
    (decCfg L D x).st.wit.getD r false = false := by
  obtain ⟨_, _, _, _, _, _, hwit, _⟩ := wf_decCfg hrow
  exact getD_of_length_le (by omega)

theorem auxGetD_ge {L D : Nat} {x : Word} (hrow : rowOK L D x = true) {r : Nat} (hr : L ≤ r) :
    (decCfg L D x).st.aux.getD r false = false := by
  obtain ⟨_, _, _, _, _, _, _, haux⟩ := wf_decCfg hrow
  exact getD_of_length_le (by omega)

/-- El bloque de lectura sobre el campo `read` devuelve `input.getD read`. -/
theorem readInp_val (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat) (hL : 1 ≤ L)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length))
    ∧ (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length))).getD
        (readVar L (x.length + gs.length)) false
      = (decCfg L D x).st.input.getD (decCfg L D x).st.read false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  obtain ⟨hp1, hp2, hc1, hc2, hcells, hr1, hr2, hw1, hw2, hi1, hi2, hipad, ht1, ht2, htpad,
    ha1, ha2, hapad, htc⟩ := form_of_sat (rowOK_sat hrow)
  have hv := readGates_val x gs hgs L hL (oRd L D) (oInp L D + (L + 1)) hr1 hr2
    (by omega) (by omega) (by omega)
  refine ⟨hv.1, ?_⟩
  rw [hv.2]
  by_cases hc : decUnaryAt (L + 1) (oRd L D) x < L
  · rw [ite_eq_left hc, rowInpGetD hrow hc,
      show (decCfg L D x).st.read = decUnaryAt (L + 1) (oRd L D) x from rfl]
  · rw [ite_eq_right hc]
    rw [show (decCfg L D x).st.read = decUnaryAt (L + 1) (oRd L D) x from rfl]
    exact (inpGetD_ge hrow (by omega)).symm

/-- El bloque de lectura sobre el campo `wread` devuelve `wit.getD wread`. -/
theorem readWit_val (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat) (hL : 1 ≤ L)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length))
    ∧ (vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length))).getD
        (readVar L (x.length + gs.length)) false
      = (decCfg L D x).st.wit.getD (decCfg L D x).st.wread false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  obtain ⟨hp1, hp2, hc1, hc2, hcells, hr1, hr2, hw1, hw2, hi1, hi2, hipad, ht1, ht2, htpad,
    ha1, ha2, hapad, htc⟩ := form_of_sat (rowOK_sat hrow)
  have hv := readGates_val x gs hgs L hL (oWrd L D) (oWit L D + (L + 1)) hw1 hw2
    (by omega) (by omega) (by omega)
  refine ⟨hv.1, ?_⟩
  rw [hv.2]
  by_cases hc : decUnaryAt (L + 1) (oWrd L D) x < L
  · rw [ite_eq_left hc, rowWitGetD hrow hc,
      show (decCfg L D x).st.wread = decUnaryAt (L + 1) (oWrd L D) x from rfl]
  · rw [ite_eq_right hc]
    rw [show (decCfg L D x).st.wread = decUnaryAt (L + 1) (oWrd L D) x from rfl]
    exact (witGetD_ge hrow (by omega)).symm

/-- En una zona donde `c0` coincide con la fila (pila, `wread` o cintas), el bit de la fila
es el bit de `encCfg c0`. -/
theorem rowBit_encCfg {L D : Nat} {x : Word} (hrow : rowOK L D x = true) (c0 : Cfg)
    (hcs : c0.cs = (decCfg L D x).cs) (hwrd : c0.st.wread = (decCfg L D x).st.wread)
    (htape : c0.st.input = (decCfg L D x).st.input ∧ c0.st.wit = (decCfg L D x).st.wit
      ∧ c0.st.aux = (decCfg L D x).st.aux)
    {i : Nat} (hi : i < cfgLen L D) (hL1 : ¬ i < L + 1)
    (hfl : ¬ (oFl L D ≤ i ∧ i < oInp L D)) (hrd : ¬ (oRd L D ≤ i ∧ i < oWrd L D)) :
    x.getD i false = (encCfg L D c0).getD i false := by
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  rw [rowGetD hrow i]
  by_cases h4 : i < oRd L D
  · exact encCfg_stable_cs (i := i) (c := decCfg L D x) (c' := c0) hcs.symm (by omega) h4
  · by_cases h5 : i < oFl L D
    · exact encCfg_stable_wrd (i := i) (c := decCfg L D x) (c' := c0) hwrd.symm (by omega) h5
    · exact encCfg_stable_tape (i := i) (c := decCfg L D x) (c' := c0)
        htape.1.symm htape.2.1.symm htape.2.2.symm (by omega) hi

/-- En la zona de `read`, si el cursor no cambia, el bit es el bit de `encCfg c0`. -/
theorem rowRd_encCfg {L D : Nat} {x : Word} (hrow : rowOK L D x = true) (c0 : Cfg)
    (hrd : c0.st.read = (decCfg L D x).st.read) {i : Nat} (h1 : oRd L D ≤ i)
    (h2 : i < oWrd L D) :
    x.getD i false = (encCfg L D c0).getD i false := by
  have hoff := offsets_lt L D
  have hW : oWrd L D = oRd L D + (L + 1) := rfl
  have hie : i = oRd L D + (i - oRd L D) := by omega
  rw [rowGetD hrow i, hie, encCfg_rd (c := decCfg L D x) (i := i - oRd L D) (by omega),
    encCfg_rd (c := c0) (i := i - oRd L D) (by omega), hrd]

/-- En la zona de banderas, un bit cuya lista `[out, flag, acc]` coincide es el bit de
`encCfg c0`. -/
theorem rowFlag_bit {L D : Nat} {x : Word} (hrow : rowOK L D x = true) (c0 : Cfg)
    {i : Nat} (h1 : oFl L D ≤ i) (h2 : i < oInp L D)
    (h : [c0.st.out, c0.st.flag, c0.st.acc].getD (i - oFl L D) false
      = [(decCfg L D x).st.out, (decCfg L D x).st.flag, (decCfg L D x).st.acc].getD
          (i - oFl L D) false) :
    x.getD i false = (encCfg L D c0).getD i false := by
  rw [rowGetD hrow i, encCfg_flag_bit (c := decCfg L D x) h1 h2, encCfg_flag_bit (c := c0) h1 h2]
  exact h.symm

/-- La lista de banderas coincide en las posiciones 1 y 2 (registros que no cambian). -/
theorem flagsList_getD_12 {L D : Nat} {x : Word} (c0 : Cfg)
    (hf : c0.st.flag = (decCfg L D x).st.flag) (ha : c0.st.acc = (decCfg L D x).st.acc)
    {i : Nat} (h1 : oFl L D ≤ i) (h2 : i < oInp L D) (hne : i ≠ oFl L D) :
    [c0.st.out, c0.st.flag, c0.st.acc].getD (i - oFl L D) false
      = [(decCfg L D x).st.out, (decCfg L D x).st.flag, (decCfg L D x).st.acc].getD
          (i - oFl L D) false := by
  have hq : i - oFl L D = 1 ∨ i - oFl L D = 2 := by
    have := off_eqs L D; omega
  rcases hq with hq | hq
  · rw [hq]; show c0.st.flag = (decCfg L D x).st.flag; exact hf
  · rw [hq]; show c0.st.acc = (decCfg L D x).st.acc; exact ha

/-- La lista de banderas coincide en las posiciones 0 y 2. -/
theorem flagsList_getD_02 {L D : Nat} {x : Word} (c0 : Cfg)
    (ho : c0.st.out = (decCfg L D x).st.out) (ha : c0.st.acc = (decCfg L D x).st.acc)
    {i : Nat} (h1 : oFl L D ≤ i) (h2 : i < oInp L D) (hne : i ≠ oFl L D + 1) :
    [c0.st.out, c0.st.flag, c0.st.acc].getD (i - oFl L D) false
      = [(decCfg L D x).st.out, (decCfg L D x).st.flag, (decCfg L D x).st.acc].getD
          (i - oFl L D) false := by
  have hq : i - oFl L D = 0 ∨ i - oFl L D = 2 := by
    have := off_eqs L D; omega
  rcases hq with hq | hq
  · rw [hq]; show c0.st.out = (decCfg L D x).st.out; exact ho
  · rw [hq]; show c0.st.acc = (decCfg L D x).st.acc; exact ha

/-- La lista de banderas coincide en las posiciones 0 y 1. -/
theorem flagsList_getD_01 {L D : Nat} {x : Word} (c0 : Cfg)
    (ho : c0.st.out = (decCfg L D x).st.out) (hf : c0.st.flag = (decCfg L D x).st.flag)
    {i : Nat} (h1 : oFl L D ≤ i) (h2 : i < oInp L D) (hne : i ≠ oFl L D + 2) :
    [c0.st.out, c0.st.flag, c0.st.acc].getD (i - oFl L D) false
      = [(decCfg L D x).st.out, (decCfg L D x).st.flag, (decCfg L D x).st.acc].getD
          (i - oFl L D) false := by
  have hq : i - oFl L D = 0 ∨ i - oFl L D = 1 := by
    have := off_eqs L D; omega
  rcases hq with hq | hq
  · rw [hq]; show c0.st.out = (decCfg L D x).st.out; exact ho
  · rw [hq]; show c0.st.flag = (decCfg L D x).st.flag; exact hf

/-! ## 7. Las ramas con lectura a posición variable -/

/-- Asignación de una rama que escribe en la bandera `k` el bit leído `rv`. -/
def asgMuxBit (L D rv k : Nat) : Nat → BVal :=
  asgRegion L D (fun i => if i = oFl L D + k then BVal.bit rv else BVal.bit i) (fun i => BVal.bit i)

/-- Asignación de `orReadNext`: `out := out || rv` y `read := read + 1`. -/
def asgMuxOrRd (L D rv : Nat) : Nat → BVal :=
  asgRegion L D (fun i => if i = oFl L D then BVal.orB (oFl L D) rv else BVal.bit i)
    (fun i => shiftBit (oRd L D) i)

/-- Cota del `shiftBit`. -/
theorem shiftBit_boundget (off i : Nat) : (shiftBit off i).bound ≤ i := by
  unfold shiftBit
  by_cases hq : i = off
  · rw [ite_eq_left hq]; simp [BVal.bound]
  · rw [ite_eq_right hq]; show i - 1 ≤ i; omega

/-- **Rama `doOp readBitToOut`**: `out := input.getD read`. -/
theorem branch_readBitToOut (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
        ++ asgGates (cfgLen L D) (asgMuxBit L D (readVar L (x.length + gs.length)) 0))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
          ++ asgGates (cfgLen L D) (asgMuxBit L D (readVar L (x.length + gs.length)) 0))).getD
          (x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
            (x.length + gs.length)).length + i) false
        = encBit L D (stepI (Instr.doOp Op.readBitToOut) (decCfg L D x)) i := by
  have hr := readInp_val x gs hgs L D hL hrow
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hgl : (readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)).length
      = 4 * (L + 1) + 1 := readGates_length L _ _ _ (by omega)
  have hbase : x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
      (x.length + gs.length)).length = readVar L (x.length + gs.length) + 1 := by
    rw [List.length_append, hgl, readVar]; omega
  let c0 : Cfg := stepI (Instr.doOp Op.readBitToOut) (decCfg L D x)
  exact branch_at x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length))
    hr.1 L D hrow c0
    (fun i => if i = oFl L D then BVal.bit (readVar L (x.length + gs.length)) else BVal.bit i)
    (fun i => BVal.bit i)
    (by
      intro i hi k hk
      by_cases h1 : i < L + 1
      · rw [asgRegion_pc _ _ h1] at hk
        have hb := pcSuccBit_bound hk
        have hlc : L + 1 ≤ cfgLen L D := by omega
        rw [hbase]; omega
      · by_cases h2 : oFl L D ≤ i ∧ i < oInp L D
        · rw [asgRegion_fl _ _ h2.1 h2.2] at hk
          by_cases hq : i = oFl L D
          · rw [ite_eq_left hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
          · rw [ite_eq_right hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
        · by_cases h3 : oRd L D ≤ i ∧ i < oWrd L D
          · rw [asgRegion_rd _ _ h3.1 h3.2 h2] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
          · rw [asgRegion_rest _ _ h1 h2 h3] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega)
    rfl rfl rfl ⟨rfl, rfl, rfl⟩
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      by_cases hq : i = oFl L D
      · rw [ite_eq_left hq]
        show (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
          (x.length + gs.length))).getD (readVar L (x.length + gs.length)) false = _
        rw [hr.2, hq, encCfg_out (c := c0)]
        rfl
      · rw [ite_eq_right hq]
        show (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
          (x.length + gs.length))).getD i false = _
        rw [vars_stable x _ i (by omega : i < x.length)]
        exact rowFlag_bit hrow c0 h1 h2
          (flagsList_getD_12 c0 rfl rfl h1 h2 hq))
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      show (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
        (x.length + gs.length))).getD i false = _
      rw [vars_stable x _ i (by omega : i < x.length)]
      exact rowRd_encCfg hrow c0 rfl h1 h2)

/-- **Rama `doOp readBitToFlag`**: `flag := input.getD read`. -/
theorem branch_readBitToFlag (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
        ++ asgGates (cfgLen L D) (asgMuxBit L D (readVar L (x.length + gs.length)) 1))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
          ++ asgGates (cfgLen L D) (asgMuxBit L D (readVar L (x.length + gs.length)) 1))).getD
          (x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
            (x.length + gs.length)).length + i) false
        = encBit L D (stepI (Instr.doOp Op.readBitToFlag) (decCfg L D x)) i := by
  have hr := readInp_val x gs hgs L D hL hrow
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hgl : (readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)).length
      = 4 * (L + 1) + 1 := readGates_length L _ _ _ (by omega)
  have hbase : x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
      (x.length + gs.length)).length = readVar L (x.length + gs.length) + 1 := by
    rw [List.length_append, hgl, readVar]; omega
  let c0 : Cfg := stepI (Instr.doOp Op.readBitToFlag) (decCfg L D x)
  exact branch_at x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length))
    hr.1 L D hrow c0
    (fun i => if i = oFl L D + 1 then BVal.bit (readVar L (x.length + gs.length))
      else BVal.bit i)
    (fun i => BVal.bit i)
    (by
      intro i hi k hk
      by_cases h1 : i < L + 1
      · rw [asgRegion_pc _ _ h1] at hk
        have hb := pcSuccBit_bound hk
        have hlc : L + 1 ≤ cfgLen L D := by omega
        rw [hbase]; omega
      · by_cases h2 : oFl L D ≤ i ∧ i < oInp L D
        · rw [asgRegion_fl _ _ h2.1 h2.2] at hk
          by_cases hq : i = oFl L D + 1
          · rw [ite_eq_left hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
          · rw [ite_eq_right hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
        · by_cases h3 : oRd L D ≤ i ∧ i < oWrd L D
          · rw [asgRegion_rd _ _ h3.1 h3.2 h2] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
          · rw [asgRegion_rest _ _ h1 h2 h3] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega)
    rfl rfl rfl ⟨rfl, rfl, rfl⟩
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      by_cases hq : i = oFl L D + 1
      · rw [ite_eq_left hq]
        show (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
          (x.length + gs.length))).getD (readVar L (x.length + gs.length)) false = _
        rw [hr.2, hq, encCfg_flag (c := c0)]
        rfl
      · rw [ite_eq_right hq]
        show (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
          (x.length + gs.length))).getD i false = _
        rw [vars_stable x _ i (by omega : i < x.length)]
        exact rowFlag_bit hrow c0 h1 h2
          (flagsList_getD_02 c0 rfl rfl h1 h2 hq))
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      show (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
        (x.length + gs.length))).getD i false = _
      rw [vars_stable x _ i (by omega : i < x.length)]
      exact rowRd_encCfg hrow c0 rfl h1 h2)

/-- **Rama `doOp witBitToFlag`**: `flag := wit.getD wread`. -/
theorem branch_witBitToFlag (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)
        ++ asgGates (cfgLen L D) (asgMuxBit L D (readVar L (x.length + gs.length)) 1))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)
          ++ asgGates (cfgLen L D) (asgMuxBit L D (readVar L (x.length + gs.length)) 1))).getD
          (x.length + (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
            (x.length + gs.length)).length + i) false
        = encBit L D (stepI (Instr.doOp Op.witBitToFlag) (decCfg L D x)) i := by
  have hr := readWit_val x gs hgs L D hL hrow
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hgl : (readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)).length
      = 4 * (L + 1) + 1 := readGates_length L _ _ _ (by omega)
  have hbase : x.length + (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
      (x.length + gs.length)).length = readVar L (x.length + gs.length) + 1 := by
    rw [List.length_append, hgl, readVar]; omega
  let c0 : Cfg := stepI (Instr.doOp Op.witBitToFlag) (decCfg L D x)
  exact branch_at x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length))
    hr.1 L D hrow c0
    (fun i => if i = oFl L D + 1 then BVal.bit (readVar L (x.length + gs.length))
      else BVal.bit i)
    (fun i => BVal.bit i)
    (by
      intro i hi k hk
      by_cases h1 : i < L + 1
      · rw [asgRegion_pc _ _ h1] at hk
        have hb := pcSuccBit_bound hk
        have hlc : L + 1 ≤ cfgLen L D := by omega
        rw [hbase]; omega
      · by_cases h2 : oFl L D ≤ i ∧ i < oInp L D
        · rw [asgRegion_fl _ _ h2.1 h2.2] at hk
          by_cases hq : i = oFl L D + 1
          · rw [ite_eq_left hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
          · rw [ite_eq_right hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
        · by_cases h3 : oRd L D ≤ i ∧ i < oWrd L D
          · rw [asgRegion_rd _ _ h3.1 h3.2 h2] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
          · rw [asgRegion_rest _ _ h1 h2 h3] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega)
    rfl rfl rfl ⟨rfl, rfl, rfl⟩
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      by_cases hq : i = oFl L D + 1
      · rw [ite_eq_left hq]
        show (vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
          (x.length + gs.length))).getD (readVar L (x.length + gs.length)) false = _
        rw [hr.2, hq, encCfg_flag (c := c0)]
        rfl
      · rw [ite_eq_right hq]
        show (vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
          (x.length + gs.length))).getD i false = _
        rw [vars_stable x _ i (by omega : i < x.length)]
        exact rowFlag_bit hrow c0 h1 h2
          (flagsList_getD_02 c0 rfl rfl h1 h2 hq))
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      show (vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
        (x.length + gs.length))).getD i false = _
      rw [vars_stable x _ i (by omega : i < x.length)]
      exact rowRd_encCfg hrow c0 rfl h1 h2)

/-- El desplazamiento del cursor `read` en la fila: `shiftBit` sobre el campo `read` vale
el bit de `encCfg c0` cuando `c0` tiene `read + 1`. -/
theorem rowRd_shift {L D : Nat} {x : Word} (hrow : rowOK L D x = true) (c0 : Cfg)
    (hrd : c0.st.read = (decCfg L D x).st.read + 1) {i : Nat} (h1 : oRd L D ≤ i)
    (h2 : i < oWrd L D) :
    (shiftBit (oRd L D) i).eval x = (encCfg L D c0).getD i false := by
  obtain ⟨_, _, _, _, _, hr1, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := form_of_sat (rowOK_sat hrow)
  have hoff := offsets_lt L D
  have hW : oWrd L D = oRd L D + (L + 1) := rfl
  rw [shiftBit_eval hr1 h1 (by omega : i < oRd L D + (L + 1))]
  have hie : i = oRd L D + (i - oRd L D) := by omega
  have hrd2 : (encCfg L D c0).getD i false
      = decide (i - oRd L D < (decCfg L D x).st.read + 1) := by
    rw [show i = oRd L D + (i - oRd L D) from by omega,
      encCfg_rd (c := c0) (i := i - oRd L D) (by omega), hrd]
    exact decide_congr (by omega)
  rw [hrd2]
  rfl

/-- **Rama `doOp orReadNext`**: `out := out || input.getD read` y `read := read + 1`. -/
theorem branch_orReadNext (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
        ++ asgGates (cfgLen L D) (asgMuxOrRd L D (readVar L (x.length + gs.length))))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
          ++ asgGates (cfgLen L D) (asgMuxOrRd L D (readVar L (x.length + gs.length))))).getD
          (x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
            (x.length + gs.length)).length + i) false
        = encBit L D (stepI (Instr.doOp Op.orReadNext) (decCfg L D x)) i := by
  have hr := readInp_val x gs hgs L D hL hrow
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hgl : (readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)).length
      = 4 * (L + 1) + 1 := readGates_length L _ _ _ (by omega)
  have hbase : x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
      (x.length + gs.length)).length = readVar L (x.length + gs.length) + 1 := by
    rw [List.length_append, hgl, readVar]; omega
  let c0 : Cfg := stepI (Instr.doOp Op.orReadNext) (decCfg L D x)
  exact branch_at x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length))
    hr.1 L D hrow c0
    (fun i => if i = oFl L D then BVal.orB (oFl L D) (readVar L (x.length + gs.length))
      else BVal.bit i)
    (fun i => shiftBit (oRd L D) i)
    (by
      intro i hi k hk
      by_cases h1 : i < L + 1
      · rw [asgRegion_pc _ _ h1] at hk
        have hb := pcSuccBit_bound hk
        have hlc : L + 1 ≤ cfgLen L D := by omega
        rw [hbase]; omega
      · by_cases h2 : oFl L D ≤ i ∧ i < oInp L D
        · rw [asgRegion_fl _ _ h2.1 h2.2] at hk
          by_cases hq : i = oFl L D
          · rw [ite_eq_left hq] at hk
            have hb := BVal.refs_le hk
            have hmax : (BVal.orB (oFl L D) (readVar L (x.length + gs.length))).bound
                = readVar L (x.length + gs.length) := by
              show max (oFl L D) (readVar L (x.length + gs.length)) = _
              exact Nat.max_eq_right (by rw [hlen, readVar]; omega)
            rw [hmax] at hb
            rw [hbase]; omega
          · rw [ite_eq_right hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
        · by_cases h3 : oRd L D ≤ i ∧ i < oWrd L D
          · rw [asgRegion_rd _ _ h3.1 h3.2 h2] at hk
            have hb := shiftBit_boundget (oRd L D) i
            have hbb := BVal.refs_le hk
            have hlc : L + 1 ≤ cfgLen L D := by omega
            rw [hbase]; omega
          · rw [asgRegion_rest _ _ h1 h2 h3] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega)
    rfl rfl rfl ⟨rfl, rfl, rfl⟩
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      by_cases hq : i = oFl L D
      · rw [ite_eq_left hq]
        show ((vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
            (x.length + gs.length))).getD (oFl L D) false
          || (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
            (x.length + gs.length))).getD (readVar L (x.length + gs.length)) false) = _
        rw [vars_stable x _ (oFl L D) (by omega : oFl L D < x.length), rowGetD hrow (oFl L D),
          encCfg_out, hr.2, hq, encCfg_out (c := c0)]
        rfl
      · rw [ite_eq_right hq]
        show (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
          (x.length + gs.length))).getD i false = _
        rw [vars_stable x _ i (by omega : i < x.length)]
        exact rowFlag_bit hrow c0 h1 h2 (flagsList_getD_12 c0 rfl rfl h1 h2 hq))
    (by
      intro i h1 h2
      show (shiftBit (oRd L D) i).evalF (fun k => (vars x (gs ++ readGates L (oRd L D)
          (oInp L D + (L + 1)) (x.length + gs.length))).getD k false) = _
      have hbd : (shiftBit (oRd L D) i).bound < x.length := by
        have := shiftBit_boundget (oRd L D) i
        have hlc : L + 1 ≤ cfgLen L D := by omega
        omega
      rw [BVal.evalF_vars x _ _ hbd]
      exact rowRd_shift hrow c0 rfl h1 h2)

/-- **Rama `doOp orAccWitBit`**: `acc := acc || wit.getD wread`. -/
theorem branch_orAccWitBit (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)
        ++ asgGates (cfgLen L D)
            (asgRegion L D (fun i => if i = oFl L D + 2
              then BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length))
              else BVal.bit i) (fun i => BVal.bit i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)
          ++ asgGates (cfgLen L D)
            (asgRegion L D (fun i => if i = oFl L D + 2
              then BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length))
              else BVal.bit i) (fun i => BVal.bit i)))).getD
          (x.length + (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
            (x.length + gs.length)).length + i) false
        = encBit L D (stepI (Instr.doOp Op.orAccWitBit) (decCfg L D x)) i := by
  have hr := readWit_val x gs hgs L D hL hrow
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hgl : (readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)).length
      = 4 * (L + 1) + 1 := readGates_length L _ _ _ (by omega)
  have hbase : x.length + (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
      (x.length + gs.length)).length = readVar L (x.length + gs.length) + 1 := by
    rw [List.length_append, hgl, readVar]; omega
  let c0 : Cfg := stepI (Instr.doOp Op.orAccWitBit) (decCfg L D x)
  exact branch_at x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length))
    hr.1 L D hrow c0
    (fun i => if i = oFl L D + 2 then BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length))
      else BVal.bit i)
    (fun i => BVal.bit i)
    (by
      intro i hi k hk
      by_cases h1 : i < L + 1
      · rw [asgRegion_pc _ _ h1] at hk
        have hb := pcSuccBit_bound hk
        have hlc : L + 1 ≤ cfgLen L D := by omega
        rw [hbase]; omega
      · by_cases h2 : oFl L D ≤ i ∧ i < oInp L D
        · rw [asgRegion_fl _ _ h2.1 h2.2] at hk
          by_cases hq : i = oFl L D + 2
          · rw [ite_eq_left hq] at hk
            have hb := BVal.refs_le hk
            have hmax : (BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length))).bound
                = readVar L (x.length + gs.length) := by
              show max (oFl L D + 2) (readVar L (x.length + gs.length)) = _
              exact Nat.max_eq_right (by rw [hlen, readVar]; omega)
            rw [hmax] at hb
            rw [hbase]; omega
          · rw [ite_eq_right hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
        · by_cases h3 : oRd L D ≤ i ∧ i < oWrd L D
          · rw [asgRegion_rd _ _ h3.1 h3.2 h2] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega
          · rw [asgRegion_rest _ _ h1 h2 h3] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            rw [hbase]; omega)
    rfl rfl rfl ⟨rfl, rfl, rfl⟩
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      by_cases hq : i = oFl L D + 2
      · rw [ite_eq_left hq]
        show ((vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
            (x.length + gs.length))).getD (oFl L D + 2) false
          || (vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
            (x.length + gs.length))).getD (readVar L (x.length + gs.length)) false) = _
        rw [vars_stable x _ (oFl L D + 2) (by omega : oFl L D + 2 < x.length),
          rowGetD hrow (oFl L D + 2), encCfg_acc, hr.2, hq, encCfg_acc (c := c0)]
        rfl
      · rw [ite_eq_right hq]
        show (vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
          (x.length + gs.length))).getD i false = _
        rw [vars_stable x _ i (by omega : i < x.length)]
        exact rowFlag_bit hrow c0 h1 h2 (flagsList_getD_01 c0 rfl rfl h1 h2 hq))
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      show (vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
        (x.length + gs.length))).getD i false = _
      rw [vars_stable x _ i (by omega : i < x.length)]
      exact rowRd_encCfg hrow c0 rfl h1 h2)

/-- **Rama `doOp orAccNotWitBit`**: `acc := acc || ¬(wit.getD wread)`. Necesita **una
puerta extra** (`Gate.neg`) porque `acc ∨ ¬b` no es una sola puerta. -/
theorem branch_orAccNotWitBit (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)
        ++ [Gate.neg (readVar L (x.length + gs.length))]
        ++ asgGates (cfgLen L D)
            (asgRegion L D (fun i => if i = oFl L D + 2
              then BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length) + 1)
              else BVal.bit i) (fun i => BVal.bit i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)
          ++ [Gate.neg (readVar L (x.length + gs.length))]
          ++ asgGates (cfgLen L D)
            (asgRegion L D (fun i => if i = oFl L D + 2
              then BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length) + 1)
              else BVal.bit i) (fun i => BVal.bit i)))).getD
          (x.length + (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)
            ++ [Gate.neg (readVar L (x.length + gs.length))]).length + i) false
        = encBit L D (stepI (Instr.doOp Op.orAccNotWitBit) (decCfg L D x)) i := by
  have hr := readWit_val x gs hgs L D hL hrow
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hgl : (readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)).length
      = 4 * (L + 1) + 1 := readGates_length L _ _ _ (by omega)
  have hbase : x.length + (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
      (x.length + gs.length)).length = readVar L (x.length + gs.length) + 1 := by
    rw [List.length_append, hgl, readVar]; omega
  have hspn : GateSpec x ((gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
      (x.length + gs.length)) ++ [Gate.neg (readVar L (x.length + gs.length))]) := by
    refine gateSpec_neg hr.1 ?_
    rw [List.length_append, hgl, readVar]; omega
  have hnval := getD_vars_append_single_new x
    (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length))
    (Gate.neg (readVar L (x.length + gs.length)))
  rw [hbase] at hnval
  have hnegv : (vars x ((gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
      (x.length + gs.length)) ++ [Gate.neg (readVar L (x.length + gs.length))])).getD
      (readVar L (x.length + gs.length) + 1) false
      = !((decCfg L D x).st.wit.getD (decCfg L D x).st.wread false) := by
    rw [hnval]
    have hev : Gate.eval (fun i => (vars x (gs ++ readGates L (oWrd L D)
        (oWit L D + (L + 1)) (x.length + gs.length))).getD i false)
        (Gate.neg (readVar L (x.length + gs.length)))
        = !((vars x (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
            (x.length + gs.length))).getD (readVar L (x.length + gs.length)) false) := rfl
    rw [hev, hr.2]
  let c0 : Cfg := stepI (Instr.doOp Op.orAccNotWitBit) (decCfg L D x)
  exact branch_at x ((gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
      (x.length + gs.length)) ++ [Gate.neg (readVar L (x.length + gs.length))])
    hspn L D hrow c0
    (fun i => if i = oFl L D + 2
      then BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length) + 1)
      else BVal.bit i)
    (fun i => BVal.bit i)
    (by
      intro i hi k hk
      have hl2 : x.length + ((gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
          (x.length + gs.length)) ++ [Gate.neg (readVar L (x.length + gs.length))]).length
          = readVar L (x.length + gs.length) + 2 := by
        rw [List.length_append, List.length_singleton]; omega
      by_cases h1 : i < L + 1
      · rw [asgRegion_pc _ _ h1] at hk
        have hb := pcSuccBit_bound hk
        have hlc : L + 1 ≤ cfgLen L D := by omega
        omega
      · by_cases h2 : oFl L D ≤ i ∧ i < oInp L D
        · rw [asgRegion_fl _ _ h2.1 h2.2] at hk
          by_cases hq : i = oFl L D + 2
          · rw [ite_eq_left hq] at hk
            have hb := BVal.refs_le hk
            have hmax : (BVal.orB (oFl L D + 2)
                (readVar L (x.length + gs.length) + 1)).bound
                = readVar L (x.length + gs.length) + 1 := by
              show max (oFl L D + 2) (readVar L (x.length + gs.length) + 1) = _
              exact Nat.max_eq_right (by rw [hlen, readVar]; omega)
            rw [hmax] at hb
            omega
          · rw [ite_eq_right hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            omega
        · by_cases h3 : oRd L D ≤ i ∧ i < oWrd L D
          · rw [asgRegion_rd _ _ h3.1 h3.2 h2] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            omega
          · rw [asgRegion_rest _ _ h1 h2 h3] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            omega)
    rfl rfl rfl ⟨rfl, rfl, rfl⟩
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      by_cases hq : i = oFl L D + 2
      · rw [ite_eq_left hq]
        show ((vars x ((gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
            (x.length + gs.length)) ++ [Gate.neg (readVar L (x.length + gs.length))])).getD
            (oFl L D + 2) false
          || (vars x ((gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
            (x.length + gs.length)) ++ [Gate.neg (readVar L (x.length + gs.length))])).getD
            (readVar L (x.length + gs.length) + 1) false) = _
        rw [getD_vars_append_blk x _ [Gate.neg (readVar L (x.length + gs.length))]
            (by rw [vars_length, List.length_append, hgl]; omega),
          vars_stable x _ (oFl L D + 2) (by omega : oFl L D + 2 < x.length), rowGetD hrow _,
          encCfg_acc, hnegv, hq, encCfg_acc (c := c0)]
        rfl
      · rw [ite_eq_right hq]
        show (vars x ((gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
          (x.length + gs.length)) ++ [Gate.neg (readVar L (x.length + gs.length))])).getD
            i false = _
        rw [getD_vars_append_blk x _ [Gate.neg (readVar L (x.length + gs.length))]
            (by rw [vars_length, List.length_append, hgl]; omega),
          vars_stable x _ i (by omega : i < x.length)]
        exact rowFlag_bit hrow c0 h1 h2 (flagsList_getD_01 c0 rfl rfl h1 h2 hq))
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      show (vars x ((gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
        (x.length + gs.length)) ++ [Gate.neg (readVar L (x.length + gs.length))])).getD
          i false = _
      rw [getD_vars_append_blk x _ [Gate.neg (readVar L (x.length + gs.length))]
          (by rw [vars_length, List.length_append, hgl]; omega),
        vars_stable x _ i (by omega : i < x.length)]
      exact rowRd_encCfg hrow c0 rfl h1 h2)

/-- **Rama `doOp auxHeadToOut`**: `out := aux.getD 0` — no necesita mux: la posición es
fija (`oAux + (L+1)`). -/
theorem branch_auxHeadToOut (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgMuxBit L D (oAux L D + (L + 1)) 0))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
          (asgMuxBit L D (oAux L D + (L + 1)) 0))).getD (x.length + gs.length + i) false
        = encBit L D (stepI (Instr.doOp Op.auxHeadToOut) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  let c0 : Cfg := stepI (Instr.doOp Op.auxHeadToOut) (decCfg L D x)
  exact branch_at x gs hgs L D hrow c0
    (fun i => if i = oFl L D then BVal.bit (oAux L D + (L + 1)) else BVal.bit i)
    (fun i => BVal.bit i)
    (by
      intro i hi k hk
      by_cases h1 : i < L + 1
      · rw [asgRegion_pc _ _ h1] at hk
        have hb := pcSuccBit_bound hk
        have hlc : L + 1 ≤ cfgLen L D := by omega
        omega
      · by_cases h2 : oFl L D ≤ i ∧ i < oInp L D
        · rw [asgRegion_fl _ _ h2.1 h2.2] at hk
          by_cases hq : i = oFl L D
          · rw [ite_eq_left hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            omega
          · rw [ite_eq_right hq] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            omega
        · by_cases h3 : oRd L D ≤ i ∧ i < oWrd L D
          · rw [asgRegion_rd _ _ h3.1 h3.2 h2] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            omega
          · rw [asgRegion_rest _ _ h1 h2 h3] at hk
            have hb := BVal.refs_le hk
            simp only [BVal.bound] at hb
            omega)
    rfl rfl rfl ⟨rfl, rfl, rfl⟩
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      by_cases hq : i = oFl L D
      · rw [ite_eq_left hq]
        show (vars x gs).getD (oAux L D + (L + 1)) false = _
        rw [vars_stable x gs (oAux L D + (L + 1)) (by omega : oAux L D + (L + 1) < x.length),
          show oAux L D + (L + 1) = oAux L D + (L + 1) + 0 from (Nat.add_zero _).symm,
          rowAuxGetD hrow (by omega : 0 < L), hq, encCfg_out (c := c0)]
        rfl
      · rw [ite_eq_right hq]
        show (vars x gs).getD i false = _
        rw [vars_stable x gs i (by omega : i < x.length)]
        exact rowFlag_bit hrow c0 h1 h2 (flagsList_getD_12 c0 rfl rfl h1 h2 hq))
    (by
      intro i h1 h2
      simp only [BVal.evalF]
      show (vars x gs).getD i false = _
      rw [vars_stable x gs i (by omega : i < x.length)]
      exact rowRd_encCfg hrow c0 rfl h1 h2)

/-! ## 8. No vacuidad: instancias sobre la fila de juguete -/

/-- **Instancia de `branch_readBitToOut`**: en la fila de juguete (`L = 2`, `D = 1`) la
cinta de entrada es `[true]` y el cursor vale `1`, así que `input[1] = false`: tras
`readBitToOut` el registro `out` es `false`. -/
example : (vars (encCfg 2 1 exCfg)
      (([] : List Gate) ++ readGates 2 (oRd 2 1) (oInp 2 1 + (2 + 1))
          ((encCfg 2 1 exCfg).length + ([] : List Gate).length)
        ++ asgGates (cfgLen 2 1)
            (asgMuxBit 2 1 (readVar 2 ((encCfg 2 1 exCfg).length
              + ([] : List Gate).length)) 0))).getD
      ((encCfg 2 1 exCfg).length
        + (([] : List Gate) ++ readGates 2 (oRd 2 1) (oInp 2 1 + (2 + 1))
            ((encCfg 2 1 exCfg).length + ([] : List Gate).length)).length + oFl 2 1) false
    = false := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_readBitToOut (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 (by decide)
    hrow).2 (oFl 2 1) (by decide : oFl 2 1 < cfgLen 2 1)
  rw [h, ← encCfg_getD (c := stepI (Instr.doOp Op.readBitToOut)
      (decCfg 2 1 (encCfg 2 1 exCfg))) (by decide : oFl 2 1 < cfgLen 2 1), encCfg_out,
    decCfg_enc exCfg_wf]
  rfl

/-- **Instancia de `branch_auxHeadToOut`**: la cabeza de `aux` en la fila de juguete es
`aux[0] = false`. -/
example : (vars (encCfg 2 1 exCfg)
      (([] : List Gate) ++ asgGates (cfgLen 2 1)
        (asgMuxBit 2 1 (oAux 2 1 + (2 + 1)) 0))).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + oFl 2 1) false = false := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_auxHeadToOut (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 (by decide)
    hrow).2 (oFl 2 1) (by decide : oFl 2 1 < cfgLen 2 1)
  rw [h, ← encCfg_getD (c := stepI (Instr.doOp Op.auxHeadToOut)
      (decCfg 2 1 (encCfg 2 1 exCfg))) (by decide : oFl 2 1 < cfgLen 2 1), encCfg_out,
    decCfg_enc exCfg_wf]
  rfl

end Riveros.Cx
