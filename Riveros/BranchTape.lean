import Riveros.BranchMux

/-!
# P14.4 (etapa 4b-4, trancha 3) — Las ramas que escriben en las cintas

La trancha 1 (`Branch.lean`) cerró las ramas de registro; la trancha 2
(`BranchMux.lean`), las de lectura a posición variable. Esta trancha cierra las nueve
ramas que **escriben** en las cintas: `Op.push b`, `Op.pop`, `Op.readBitPush`,
`Op.readBitNext`, `Op.clearAux`, `Op.inputToAux`, `Op.swapInAux`, `Op.clearWit`,
`Op.witPrependOut`.

## El obstáculo y su solución

En la trancha 2 las cintas quedaban iguales; aquí el campo de datos
`dataField L w = unary (L+1) |w| ++ pad L w` cambia bit a bit, y el cambio no es local
por posición sino un **desplazamiento**:

- `Op.push b`: la longitud unaria se desplaza (|w| ↦ |w|+1) y el contenido también: el
  bit i del campo pasa a ser el bit i-1, salvo en dos posiciones fijas (el primer
  bit de la longitud, constante true, y el primer bit del contenido, el bit empujado).
- `Op.pop`: al revés (i ↦ i+1), con dos posiciones forzadas a false: el último bit de
  la longitud (off+L) y el último del contenido (off+2L). La segunda usa |w| ≤ L
  (la fila es válida), de modo que w[L] = false.
- `Op.clearAux` / `Op.clearWit`: el campo queda a false.
- `Op.inputToAux` / `Op.swapInAux`: copia de un campo de cinta a otro (desplazamiento fijo).

Todo eso cabe en el lenguaje `BVal`: las funciones de bit son `BVal.cst` y `BVal.bit`
(en i-1 o en i+1), y las posiciones especiales (i = off, i = off+L) son condiciones sobre
el **índice** (tiempo de compilación), no sobre los datos. El circuito sigue teniendo una
puerta por bit.

## Secciones

1. **`asgZones`**: la asignación general de una rama `Instr.doOp` por zonas (pila,
   `St.read`, `St.wread`, banderas, cintas) y **`branch_zones`**, el teorema genérico: si
   las cinco zonas evalúan a los bits de `encCfg c0`, el bloque calcula `encCfg c0`.
2. **Campos de cinta**: `encCfg_*_field`, `dataPush`, `dataPop`, `dataField_push`,
   `dataField_pop`, `dataField_nil`, y la evaluación sobre la fila (`dataPush_evalF`,
   `dataPop_evalF`).
3. **Zonas sin cambio**: `zone_cs_bit`, `zone_rd_bit`, `zone_wr_bit`, `zone_wr_zero`,
   `zone_fl_bit`, `zone_inp_bit`, `zone_wit_bit`, `zone_aux_bit`.
4. **Valor por campo**: `auxPush_val`, `auxPop_val`, `auxZero_val`, `auxCopy_val`,
   `witZero_val`, `witPush_val`, `inpSwap_val`.
5. **Las nueve ramas** (todas con 1 ≤ L).
6. **`WF` y desbordamiento**: qué ramas conservan `WF` y cuándo `Op.push` la pierde
   (|aux| = L): el teorema de la rama no necesita `WF c0`, pero el tableau sí.
7. **No vacuidad**: tres ejemplos sobre la fila de juguete (`exCfg`, L = 2, D = 1): `Op.pop`,
   `Op.witPrependOut` y el desbordamiento de `Op.push`.

Pendiente (trancha 4): las ramas de control (`Instr.br`, `Instr.enter`, `Instr.enterB`,
`Instr.loopStep`), el constructor de CNF, la corrección global y el ensamblaje.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## 1. El marco de cinco zonas -/

/-- Asignación por zonas de una rama `doOp`: contador `+1`; pila `[oCsN, oRd)`,
`read` `[oRd, oWrd)`, `wread` `[oWrd, oFl)`, banderas `[oFl, oInp)` y cintas
`[oInp, cfgLen)` según las cinco funciones dadas. -/
def asgZones (L D : Nat) (fcs frd fwr ffl fta : Nat → BVal) (i : Nat) : BVal :=
  if i < L + 1 then pcSuccBit i
  else if i < oRd L D then fcs i
  else if i < oWrd L D then frd i
  else if i < oFl L D then fwr i
  else if i < oInp L D then ffl i
  else if i < cfgLen L D then fta i
  else BVal.bit i

theorem asgZones_pc {L D : Nat} {fcs frd fwr ffl fta : Nat → BVal} {i : Nat}
    (h : i < L + 1) : asgZones L D fcs frd fwr ffl fta i = pcSuccBit i := by
  unfold asgZones; rw [ite_eq_left h]

theorem asgZones_cs {L D : Nat} {fcs frd fwr ffl fta : Nat → BVal} {i : Nat}
    (h1 : oCsN L D ≤ i) (h2 : i < oRd L D) :
    asgZones L D fcs frd fwr ffl fta i = fcs i := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgZones
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_left h2]

theorem asgZones_rd {L D : Nat} {fcs frd fwr ffl fta : Nat → BVal} {i : Nat}
    (h1 : oRd L D ≤ i) (h2 : i < oWrd L D) :
    asgZones L D fcs frd fwr ffl fta i = frd i := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgZones
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_right (by omega : ¬ i < oRd L D),
    ite_eq_left h2]

theorem asgZones_wr {L D : Nat} {fcs frd fwr ffl fta : Nat → BVal} {i : Nat}
    (h1 : oWrd L D ≤ i) (h2 : i < oFl L D) :
    asgZones L D fcs frd fwr ffl fta i = fwr i := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgZones
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_right (by omega : ¬ i < oRd L D),
    ite_eq_right (by omega : ¬ i < oWrd L D), ite_eq_left h2]

theorem asgZones_fl {L D : Nat} {fcs frd fwr ffl fta : Nat → BVal} {i : Nat}
    (h1 : oFl L D ≤ i) (h2 : i < oInp L D) :
    asgZones L D fcs frd fwr ffl fta i = ffl i := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgZones
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_right (by omega : ¬ i < oRd L D),
    ite_eq_right (by omega : ¬ i < oWrd L D), ite_eq_right (by omega : ¬ i < oFl L D),
    ite_eq_left h2]

theorem asgZones_tape {L D : Nat} {fcs frd fwr ffl fta : Nat → BVal} {i : Nat}
    (h1 : oInp L D ≤ i) (h2 : i < cfgLen L D) :
    asgZones L D fcs frd fwr ffl fta i = fta i := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgZones
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_right (by omega : ¬ i < oRd L D),
    ite_eq_right (by omega : ¬ i < oWrd L D), ite_eq_right (by omega : ¬ i < oFl L D),
    ite_eq_right (by omega : ¬ i < oInp L D), ite_eq_left h2]

/-- Cota de las cinco funciones de zona: cada referencia cabe en la base `B`. -/
structure ZBound (L D B : Nat) (fcs frd fwr ffl fta : Nat → BVal) : Prop where
  cs : ∀ i, oCsN L D ≤ i → i < oRd L D → (fcs i).bound < B
  rd : ∀ i, oRd L D ≤ i → i < oWrd L D → (frd i).bound < B
  wr : ∀ i, oWrd L D ≤ i → i < oFl L D → (fwr i).bound < B
  fl : ∀ i, oFl L D ≤ i → i < oInp L D → (ffl i).bound < B
  ta : ∀ i, oInp L D ≤ i → i < cfgLen L D → (fta i).bound < B

theorem cfgLen_pos (L D : Nat) : 1 ≤ cfgLen L D := by
  have h := offsets_lt L D
  omega

/-- La identidad: el bit `i` de la fila siguiente es el bit `i` de la fila. -/
abbrev zId : Nat → BVal := fun i => BVal.bit i

/-- La constante `false` (para las zonas que se ponen a cero). -/
abbrev zZero : Nat → BVal := fun _ => BVal.cst false

theorem zb_bit {L D B i : Nat} (hi : i < cfgLen L D) (hB : cfgLen L D ≤ B) :
    (BVal.bit i).bound < B := by
  show i < B
  omega

theorem zb_cst {B : Nat} (hB : 1 ≤ B) (b : Bool) : (BVal.cst b).bound < B := by
  show 0 < B
  omega

/-- **Cota por zonas**: si cada zona está acotada por `B`, toda referencia del bloque cabe
en `x.length + gs.length`. -/
theorem asgZones_fit {L D B : Nat} (fcs frd fwr ffl fta : Nat → BVal)
    (hb : ZBound L D B fcs frd fwr ffl fta) {x : Word} {gs : List Gate}
    (hlen : x.length = cfgLen L D) (_hcfg : cfgLen L D ≤ B)
    (hB2 : B ≤ x.length + gs.length) {i k : Nat} (hi : i < cfgLen L D)
    (hk : k ∈ (asgZones L D fcs frd fwr ffl fta i).gate.refs) :
    k < x.length + gs.length := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  by_cases h1 : i < L + 1
  · rw [asgZones_pc (fcs := fcs) (frd := frd) (fwr := fwr) (ffl := ffl) (fta := fta) h1] at hk
    have h := pcSuccBit_bound hk
    omega
  · by_cases h2 : i < oRd L D
    · have hlo : oCsN L D ≤ i := by omega
      rw [asgZones_cs hlo h2] at hk
      have h := BVal.refs_le hk
      have h' := hb.cs i hlo h2
      omega
    · by_cases h3 : i < oWrd L D
      · rw [asgZones_rd (by omega) h3] at hk
        have h := BVal.refs_le hk
        have h' := hb.rd i (by omega) h3
        omega
      · by_cases h4 : i < oFl L D
        · rw [asgZones_wr (by omega) h4] at hk
          have h := BVal.refs_le hk
          have h' := hb.wr i (by omega) h4
          omega
        · by_cases h5 : i < oInp L D
          · rw [asgZones_fl (by omega) h5] at hk
            have h := BVal.refs_le hk
            have h' := hb.fl i (by omega) h5
            omega
          · rw [asgZones_tape (by omega) hi] at hk
            have h := BVal.refs_le hk
            have h' := hb.ta i (by omega) hi
            omega

/-- **Rama genérica por zonas**: si `c0` es la configuración siguiente (`pc+1` y las
cinco zonas dadas por los bits de `encCfg c0`), el bloque calcula `encCfg c0`. -/
theorem branch_zones (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) (c0 : Cfg)
    (fcs frd fwr ffl fta : Nat → BVal)
    (hfit : ∀ i, i < cfgLen L D → ∀ k, k ∈ (asgZones L D fcs frd fwr ffl fta i).gate.refs →
      k < x.length + gs.length)
    (hpc : c0.pc = (decCfg L D x).pc + 1)
    (hcs : ∀ i, oCsN L D ≤ i → i < oRd L D →
      (fcs i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false)
    (hrd : ∀ i, oRd L D ≤ i → i < oWrd L D →
      (frd i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false)
    (hwr : ∀ i, oWrd L D ≤ i → i < oFl L D →
      (fwr i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false)
    (hfl : ∀ i, oFl L D ≤ i → i < oInp L D →
      (ffl i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false)
    (hta : ∀ i, oInp L D ≤ i → i < cfgLen L D →
      (fta i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false) :
    GateSpec x (gs ++ asgGates (cfgLen L D) (asgZones L D fcs frd fwr ffl fta))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D) (asgZones L D fcs frd fwr ffl fta))).getD
            (x.length + gs.length + i) false
          = encBit L D c0 i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  obtain ⟨hp1, hp2, hc1, hc2, hcells, hr1, hr2, hw1, hw2, hi1, hi2, hipad, ht1, ht2, htpad,
    ha1, ha2, hapad, htc⟩ := form_of_sat (rowOK_sat hrow)
  obtain ⟨hspec, hval⟩ := asgGates_spec_at x gs hgs (cfgLen L D)
    (asgZones L D fcs frd fwr ffl fta) (fun i hi k hk => hfit i hi k hk)
  refine ⟨hspec, fun i hi => ?_⟩
  rw [hval i hi, ← encCfg_getD (c := c0) hi]
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  by_cases h1 : i < L + 1
  · rw [asgZones_pc (fcs := fcs) (frd := frd) (fwr := fwr) (ffl := ffl) (fta := fta) h1,
      BVal.evalF_vars x gs (pcSuccBit i) (by have := pcSuccBit_boundget i; omega),
      pcSuccBit_eval hp1 h1, encCfg_pc (c := c0) h1, hpc]
  · by_cases h2 : i < oRd L D
    · have hlo : oCsN L D ≤ i := by omega
      rw [asgZones_cs (fcs := fcs) (frd := frd) (fwr := fwr) (ffl := ffl) (fta := fta) hlo h2]
      exact hcs i hlo h2
    · by_cases h3 : i < oWrd L D
      · rw [asgZones_rd (fcs := fcs) (frd := frd) (fwr := fwr) (ffl := ffl) (fta := fta)
          (by omega) h3]
        exact hrd i (by omega) h3
      · by_cases h4 : i < oFl L D
        · rw [asgZones_wr (fcs := fcs) (frd := frd) (fwr := fwr) (ffl := ffl) (fta := fta)
            (by omega) h4]
          exact hwr i (by omega) h4
        · by_cases h5 : i < oInp L D
          · rw [asgZones_fl (fcs := fcs) (frd := frd) (fwr := fwr) (ffl := ffl) (fta := fta)
              (by omega) h5]
            exact hfl i (by omega) h5
          · rw [asgZones_tape (fcs := fcs) (frd := frd) (fwr := fwr) (ffl := ffl) (fta := fta)
              (by omega) hi]
            exact hta i (by omega) hi

/-! ## 2. Los campos de cinta: longitud, contenido y desplazamientos -/

/-- Bit del campo tras empujar `c` en la cabeza: `off` (longitud `=0`, constante `true`),
`off+(L+1)` (primer bit del contenido, el bit empujado) y el resto copia el bit anterior. -/
def dataPush (L off : Nat) (c : BVal) (i : Nat) : BVal :=
  if i = off then BVal.cst true
  else if i = off + (L + 1) then c
  else BVal.bit (i - 1)

/-- Bit del campo tras quitar la cabeza: dos posiciones a `false` (último de la longitud
`off+L` y último del contenido `off+2L`) y el resto copia el bit siguiente. -/
def dataPop (L off : Nat) (i : Nat) : BVal :=
  if i = off + L then BVal.cst false
  else if i = off + 2 * L then BVal.cst false
  else BVal.bit (i + 1)

theorem dataPush_true (L off j : Nat) (c : BVal) (h : j = off) :
    dataPush L off c j = BVal.cst true := by
  rw [h]; unfold dataPush; rw [ite_eq_left rfl]

theorem dataPush_at (L off j : Nat) (c : BVal) (h : j = off + (L + 1)) :
    dataPush L off c j = c := by
  rw [h]
  have hne : off + (L + 1) ≠ off := by omega
  unfold dataPush
  rw [ite_eq_right hne, ite_eq_left rfl]

theorem dataPush_bit {L off i : Nat} (c : BVal) (h0 : i ≠ off) (h1 : i ≠ off + (L + 1)) :
    dataPush L off c i = BVal.bit (i - 1) := by
  unfold dataPush; rw [ite_eq_right h0, ite_eq_right h1]

theorem dataPop_len (L off j : Nat) (h : j = off + L) :
    dataPop L off j = BVal.cst false := by
  rw [h]; unfold dataPop; rw [ite_eq_left rfl]

theorem dataPop_last (L off j : Nat) (hL : 1 ≤ L) (h : j = off + 2 * L) :
    dataPop L off j = BVal.cst false := by
  rw [h]
  have hne : off + 2 * L ≠ off + L := by omega
  unfold dataPop
  rw [ite_eq_right hne, ite_eq_left rfl]

theorem dataPop_bit {L off i : Nat} (h0 : i ≠ off + L) (h1 : i ≠ off + 2 * L) :
    dataPop L off i = BVal.bit (i + 1) := by
  unfold dataPop; rw [ite_eq_right h0, ite_eq_right h1]

theorem dataPush_bound {L off i B : Nat} {c : BVal} (hi : i < off + (L + 1) + L)
    (hB : off + (L + 1) + L ≤ B) (hc : c.bound < B) :
    (dataPush L off c i).bound < B := by
  by_cases h0 : i = off
  · rw [dataPush_true L off i c h0]; exact zb_cst (by omega) true
  · by_cases h1 : i = off + (L + 1)
    · rw [dataPush_at L off i c h1]; exact hc
    · rw [dataPush_bit (L := L) (off := off) c h0 h1]; show i - 1 < B; omega

theorem dataPop_bound {L off i B : Nat} (hi : i < off + 2 * L + 1)
    (hB : off + 2 * L + 1 ≤ B) : (dataPop L off i).bound < B := by
  by_cases h1 : i = off + L
  · rw [dataPop_len L off i h1]; exact zb_cst (by omega) false
  · by_cases h2 : i = off + 2 * L
    · rw [dataPop_last L off i (by omega) h2]; exact zb_cst (by omega) false
    · rw [dataPop_bit (L := L) (off := off) h1 h2]; show i + 1 < B; omega

/-- El campo `input` de `encCfg` es `dataField L input`. -/
theorem encCfg_inp_field {L D : Nat} {c : Cfg} {j : Nat} (hj : j < (L + 1) + L) :
    (encCfg L D c).getD (oInp L D + j) false = (dataField L c.st.input).getD j false := by
  by_cases h : j < L + 1
  · rw [dataField_getD_len h]; exact encCfg_inp_len h
  · obtain ⟨k, hk, hkl⟩ : ∃ k, j = (L + 1) + k ∧ k < L := ⟨j - (L + 1), by omega, by omega⟩
    rw [hk]
    have e : oInp L D + ((L + 1) + k) = oInp L D + (L + 1) + k := by omega
    rw [e, encCfg_inp_bit (i := k) hkl, dataField_getD_bit]

theorem encCfg_wit_field {L D : Nat} {c : Cfg} {j : Nat} (hj : j < (L + 1) + L) :
    (encCfg L D c).getD (oWit L D + j) false = (dataField L c.st.wit).getD j false := by
  by_cases h : j < L + 1
  · rw [dataField_getD_len h]; exact encCfg_wit_len h
  · obtain ⟨k, hk, hkl⟩ : ∃ k, j = (L + 1) + k ∧ k < L := ⟨j - (L + 1), by omega, by omega⟩
    rw [hk]
    have e : oWit L D + ((L + 1) + k) = oWit L D + (L + 1) + k := by omega
    rw [e, encCfg_wit_bit (i := k) hkl, dataField_getD_bit]

theorem encCfg_aux_field {L D : Nat} {c : Cfg} {j : Nat} (hj : j < (L + 1) + L) :
    (encCfg L D c).getD (oAux L D + j) false = (dataField L c.st.aux).getD j false := by
  by_cases h : j < L + 1
  · rw [dataField_getD_len h]; exact encCfg_aux_len h
  · obtain ⟨k, hk, hkl⟩ : ∃ k, j = (L + 1) + k ∧ k < L := ⟨j - (L + 1), by omega, by omega⟩
    rw [hk]
    have e : oAux L D + ((L + 1) + k) = oAux L D + (L + 1) + k := by omega
    rw [e, encCfg_aux_bit (i := k) hkl, dataField_getD_bit]

/-- Un bit de la fila en el campo `aux` es el bit de `dataField` de la cinta. -/
theorem rowAuxField {L D : Nat} {x : Word} (hrow : rowOK L D x = true) {j : Nat}
    (hj : j < (L + 1) + L) :
    x.getD (oAux L D + j) false = (dataField L (decCfg L D x).st.aux).getD j false := by
  rw [rowGetD hrow, encCfg_aux_field hj]

theorem rowWitField {L D : Nat} {x : Word} (hrow : rowOK L D x = true) {j : Nat}
    (hj : j < (L + 1) + L) :
    x.getD (oWit L D + j) false = (dataField L (decCfg L D x).st.wit).getD j false := by
  rw [rowGetD hrow, encCfg_wit_field hj]

theorem getD_cons_succ_word (b : Bool) (r : Word) (k : Nat) :
    (b :: r).getD (k + 1) false = r.getD k false := by simp

theorem getD_cons_zero_word (b : Bool) (r : Word) :
    (b :: r).getD 0 false = b := by simp

theorem getD_tail_word (w : Word) (k : Nat) :
    w.tail.getD k false = w.getD (k + 1) false := by
  cases w with
  | nil => rfl
  | cons b r => exact (getD_cons_succ_word b r k).symm

theorem length_tail_word (w : Word) : w.tail.length = w.length - 1 := by
  cases w <;> simp

/-- **`push` en un campo de datos**: `dataField L (b :: w)` es `dataField L w` desplazado
un bit, con `true` en el bit 0 y `b` en el primer bit del contenido (`L+1`). -/
theorem dataField_push (L : Nat) (b : Bool) (w : Word) {j : Nat}
    (_hj : j < (L + 1) + L) :
    (dataField L (b :: w)).getD j false
      = (dataPush L 0 (BVal.cst b) j).eval (dataField L w) := by
  by_cases h0 : j = 0
  · rw [dataPush_true L 0 j (BVal.cst b) h0]
    show (dataField L (b :: w)).getD j false = true
    rw [h0, dataField_getD_len (by omega : 0 < L + 1)]
    exact decide_eq_true (by simp)
  · by_cases h1 : j = L + 1
    · rw [dataPush_at L 0 j (BVal.cst b) (by omega)]
      show (dataField L (b :: w)).getD j false = b
      rw [h1, show (L : Nat) + 1 = (L + 1) + 0 from rfl, dataField_getD_bit (i := 0)]
      exact getD_cons_zero_word b w
    · rw [dataPush_bit (L := L) (off := 0) (i := j) (BVal.cst b) (by omega) (by omega),
        BVal.eval_bit]
      by_cases hLt : j < L + 1
      · rw [dataField_getD_len (by omega : j < L + 1), List.length_cons,
          dataField_getD_len (by omega : j - 1 < L + 1)]
        exact decide_congr (by omega)
      · obtain ⟨k, hk⟩ : ∃ k, j = (L + 1) + (k + 1) := ⟨j - (L + 1) - 1, by omega⟩
        rw [hk, dataField_getD_bit (i := k + 1), getD_cons_succ_word]
        rw [show (L + 1) + (k + 1) - 1 = L + 1 + k from by omega,
          dataField_getD_bit (i := k)]

/-- **`pop` en un campo de datos**: `dataField L w.tail` es `dataField L w` desplazado al
otro lado, con `false` en el último bit de la longitud (`L`) y en el último del contenido
(`2L`); la segunda usa que el contenido se rellena a ceros (`|w| ≤ L`). -/
theorem dataField_pop (L : Nat) (hL : 1 ≤ L) (w : Word) (hw : w.length ≤ L) {j : Nat}
    (_hj : j < (L + 1) + L) :
    (dataField L w.tail).getD j false = (dataPop L 0 j).eval (dataField L w) := by
  by_cases h1 : j = 0 + L
  · rw [dataPop_len L 0 j h1]
    show (dataField L w.tail).getD j false = false
    rw [h1, dataField_getD_len (by omega : 0 + L < L + 1), length_tail_word]
    exact decide_eq_false (by omega)
  · by_cases h2 : j = 0 + 2 * L
    · rw [dataPop_last L 0 j hL h2]
      show (dataField L w.tail).getD j false = false
      have e : j = (L + 1) + (L - 1) := by omega
      rw [e, dataField_getD_bit (i := L - 1), getD_tail_word]
      have e2 : L - 1 + 1 = L := by omega
      rw [e2]
      exact getD_of_length_le (w := w) (by omega)
    · rw [dataPop_bit (L := L) (off := 0) (i := j) (by omega) (by omega), BVal.eval_bit]
      by_cases hLt : j < L
      · rw [dataField_getD_len (by omega : j < L + 1),
          dataField_getD_len (by omega : j + 1 < L + 1), length_tail_word]
        exact decide_congr (by omega)
      · obtain ⟨k, hk⟩ : ∃ k, j = (L + 1) + k := ⟨j - (L + 1), by omega⟩
        rw [hk, dataField_getD_bit (i := k), getD_tail_word]
        rw [show (L + 1) + k + 1 = L + 1 + (k + 1) from by omega,
          dataField_getD_bit (i := k + 1)]

theorem dataField_nil (L : Nat) {j : Nat} (hj : j < (L + 1) + L) :
    (dataField L ([] : Word)).getD j false = false := by
  by_cases h : j < L + 1
  · rw [dataField_getD_len h]; exact decide_eq_false (by simp)
  · obtain ⟨k, hk, hkl⟩ : ∃ k, j = (L + 1) + k ∧ k < L := ⟨j - (L + 1), by omega, by omega⟩
    rw [hk]
    have e : (L + 1) + k = L + 1 + k := by omega
    rw [e, dataField_getD_bit]
    rfl

/-- **Evaluación de `dataPush` sobre la fila**: el bit del campo desplazado es el del
`dataField` con la cabeza `v` delante. -/
theorem dataPush_evalF {L : Nat} {x : Word} {gs : List Gate} {off : Nat} {w : Word}
    (hfield : ∀ j, j < (L + 1) + L → x.getD (off + j) false = (dataField L w).getD j false)
    (_hlen : off + ((L + 1) + L) ≤ x.length)
    {c : BVal} {v : Bool} (hfv : c.evalF (fun k => (vars x gs).getD k false) = v)
    {j : Nat} (hj : j < (L + 1) + L) :
    (dataPush L off c (off + j)).evalF (fun k => (vars x gs).getD k false)
      = (dataField L (v :: w)).getD j false := by
  rw [dataField_push L v w hj]
  by_cases h0 : j = 0
  · rw [h0]
    show (dataPush L off c (off + 0)).evalF (fun k => (vars x gs).getD k false)
      = (dataPush L 0 (BVal.cst v) 0).eval (dataField L w)
    rw [Nat.add_zero, dataPush_true L off off c rfl, dataPush_true L 0 0 (BVal.cst v) rfl]
    rfl
  · by_cases h1 : j = L + 1
    · rw [h1]
      show (dataPush L off c (off + (L + 1))).evalF (fun k => (vars x gs).getD k false)
        = (dataPush L 0 (BVal.cst v) (L + 1)).eval (dataField L w)
      rw [dataPush_at L off (off + (L + 1)) c rfl,
        dataPush_at L 0 (L + 1) (BVal.cst v) (by omega), hfv]
      rfl
    · rw [dataPush_bit (L := L) (off := off) (i := off + j) c (by omega) (by omega),
        dataPush_bit (L := L) (off := 0) (i := j) (BVal.cst v) (by omega) (by omega),
        BVal.eval_bit]
      show (vars x gs).getD (off + j - 1) false = (dataField L w).getD (j - 1) false
      have e : off + j - 1 = off + (j - 1) := by omega
      rw [e, vars_stable x gs (off + (j - 1)) (by omega)]
      exact hfield (j - 1) (by omega)

/-- **Evaluación de `dataPop` sobre la fila**. -/
theorem dataPop_evalF {L : Nat} (hL : 1 ≤ L) {x : Word} {gs : List Gate} {off : Nat}
    {w : Word}
    (hfield : ∀ j, j < (L + 1) + L → x.getD (off + j) false = (dataField L w).getD j false)
    (_hlen : off + ((L + 1) + L) ≤ x.length) (hw : w.length ≤ L)
    {j : Nat} (hj : j < (L + 1) + L) :
    (dataPop L off (off + j)).evalF (fun k => (vars x gs).getD k false)
      = (dataField L w.tail).getD j false := by
  rw [dataField_pop L hL w hw hj]
  by_cases h1 : j = L
  · rw [h1]
    show (dataPop L off (off + L)).evalF (fun k => (vars x gs).getD k false)
      = (dataPop L 0 L).eval (dataField L w)
    rw [dataPop_len L off (off + L) rfl, dataPop_len L 0 L (by omega)]
    rfl
  · by_cases h2 : j = 2 * L
    · rw [h2]
      show (dataPop L off (off + 2 * L)).evalF (fun k => (vars x gs).getD k false)
        = (dataPop L 0 (2 * L)).eval (dataField L w)
      rw [dataPop_last L off (off + 2 * L) hL rfl, dataPop_last L 0 (2 * L) hL (by omega)]
      rfl
    · rw [dataPop_bit (L := L) (off := off) (i := off + j) (by omega) (by omega),
        dataPop_bit (L := L) (off := 0) (i := j) (by omega) (by omega), BVal.eval_bit]
      show (vars x gs).getD (off + j + 1) false = (dataField L w).getD (j + 1) false
      have e : off + j + 1 = off + (j + 1) := by omega
      rw [e, vars_stable x gs (off + (j + 1)) (by omega)]
      exact hfield (j + 1) (by omega)

/-! ## 3. Zonas sin cambio -/

/-- La lista de banderas coincide en la posición que se pida. -/
theorem flagsList_getD_all {L D : Nat} {x : Word} (c0 : Cfg)
    (ho : c0.st.out = (decCfg L D x).st.out)
    (hf : c0.st.flag = (decCfg L D x).st.flag)
    (ha : c0.st.acc = (decCfg L D x).st.acc)
    {i : Nat} (h1 : oFl L D ≤ i) (h2 : i < oInp L D) :
    [c0.st.out, c0.st.flag, c0.st.acc].getD (i - oFl L D) false
      = [(decCfg L D x).st.out, (decCfg L D x).st.flag, (decCfg L D x).st.acc].getD
          (i - oFl L D) false := by
  have hq : i - oFl L D = 0 ∨ i - oFl L D = 1 ∨ i - oFl L D = 2 := by
    have := oInp_eq L D; omega
  rcases hq with hq | hq | hq <;> rw [hq]
  · show c0.st.out = _; exact ho
  · show c0.st.flag = _; exact hf
  · show c0.st.acc = _; exact ha

theorem zone_cs_bit (x : Word) (gs : List Gate) (L D : Nat) (hrow : rowOK L D x = true)
    {c0 : Cfg} (hcs : c0.cs = (decCfg L D x).cs) {i : Nat} (h1 : oCsN L D ≤ i)
    (h2 : i < oRd L D) :
    (BVal.bit i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  show (vars x gs).getD i false = _
  rw [vars_stable x gs i (by omega), rowGetD hrow i]
  exact encCfg_stable_cs (i := i) (c := decCfg L D x) (c' := c0) hcs.symm h1 h2

theorem zone_rd_bit (x : Word) (gs : List Gate) (L D : Nat) (hrow : rowOK L D x = true)
    {c0 : Cfg} (hrd : c0.st.read = (decCfg L D x).st.read) {i : Nat} (h1 : oRd L D ≤ i)
    (h2 : i < oWrd L D) :
    (BVal.bit i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  show (vars x gs).getD i false = _
  rw [vars_stable x gs i (by omega), rowGetD hrow i]
  exact encCfg_stable_rd (i := i) (c := decCfg L D x) (c' := c0) hrd.symm h1 h2

theorem zone_wr_bit (x : Word) (gs : List Gate) (L D : Nat) (hrow : rowOK L D x = true)
    {c0 : Cfg} (hwrd : c0.st.wread = (decCfg L D x).st.wread) {i : Nat} (h1 : oWrd L D ≤ i)
    (h2 : i < oFl L D) :
    (BVal.bit i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  show (vars x gs).getD i false = _
  rw [vars_stable x gs i (by omega), rowGetD hrow i]
  exact encCfg_stable_wrd (i := i) (c := decCfg L D x) (c' := c0) hwrd.symm h1 h2

theorem zone_wr_zero (x : Word) (gs : List Gate) (L D : Nat) (_hrow : rowOK L D x = true)
    {c0 : Cfg} (hwrd : c0.st.wread = 0) {i : Nat} (h1 : oWrd L D ≤ i) (h2 : i < oFl L D) :
    (BVal.cst false).evalF (fun k => (vars x gs).getD k false)
      = (encCfg L D c0).getD i false := by
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  show false = (encCfg L D c0).getD i false
  have e : i = oWrd L D + (i - oWrd L D) := by omega
  rw [e, encCfg_wrd (c := c0) (i := i - oWrd L D) (by omega), hwrd]
  exact (decide_eq_false (by omega)).symm

theorem zone_fl_bit (x : Word) (gs : List Gate) (L D : Nat) (hrow : rowOK L D x = true)
    {c0 : Cfg} (ho : c0.st.out = (decCfg L D x).st.out)
    (hf : c0.st.flag = (decCfg L D x).st.flag)
    (ha : c0.st.acc = (decCfg L D x).st.acc)
    {i : Nat} (h1 : oFl L D ≤ i) (h2 : i < oInp L D) :
    (BVal.bit i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  show (vars x gs).getD i false = _
  rw [vars_stable x gs i (by omega)]
  exact rowFlag_bit hrow c0 h1 h2 (flagsList_getD_all c0 ho hf ha h1 h2)

theorem zone_inp_bit (x : Word) (gs : List Gate) (L D : Nat) (hrow : rowOK L D x = true)
    {c0 : Cfg} (hinp : c0.st.input = (decCfg L D x).st.input) {i : Nat} (h1 : oInp L D ≤ i)
    (h2 : i < oWit L D) :
    (BVal.bit i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  show (vars x gs).getD i false = _
  rw [vars_stable x gs i (by omega), rowGetD hrow i]
  exact encCfg_stable_inp (i := i) (c := decCfg L D x) (c' := c0) hinp.symm h1 h2

theorem zone_wit_bit (x : Word) (gs : List Gate) (L D : Nat) (hrow : rowOK L D x = true)
    {c0 : Cfg} (hwit : c0.st.wit = (decCfg L D x).st.wit) {i : Nat} (h1 : oWit L D ≤ i)
    (h2 : i < oAux L D) :
    (BVal.bit i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  show (vars x gs).getD i false = _
  rw [vars_stable x gs i (by omega), rowGetD hrow i]
  exact encCfg_stable_wit (i := i) (c := decCfg L D x) (c' := c0) hwit.symm h1 h2

/-- Zona `aux` sin cambio. -/
theorem zone_aux_bit (x : Word) (gs : List Gate) (L D : Nat) (hrow : rowOK L D x = true)
    {c0 : Cfg} (haux : c0.st.aux = (decCfg L D x).st.aux) {i : Nat} (h1 : oAux L D ≤ i)
    (h2 : i < cfgLen L D) :
    (BVal.bit i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  show (vars x gs).getD i false = _
  rw [vars_stable x gs i (by omega), rowGetD hrow i]
  exact encCfg_stable_aux (i := i) (c := decCfg L D x) (c' := c0) haux.symm h1 h2

/-- El registro `out` de la fila como `BVal` (semilla de `witPrependOut`). -/
theorem bit_out_evalF (x : Word) (gs : List Gate) (L D : Nat) (hrow : rowOK L D x = true) :
    (BVal.bit (oFl L D)).evalF (fun k => (vars x gs).getD k false)
      = (decCfg L D x).st.out := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  show (vars x gs).getD (oFl L D) false = (decCfg L D x).st.out
  rw [vars_stable x gs (oFl L D) (by omega), rowGetD hrow (oFl L D), encCfg_out]

/-! ## 4. Valor por campo: las escrituras -/

/-- `aux := v :: aux` (el bit `v` lo da la constante `c` del bloque). -/
theorem auxPush_val (x : Word) (gs : List Gate) (L D : Nat) (_hL : 1 ≤ L)
    (hrow : rowOK L D x = true) (c0 : Cfg) (c : BVal) (v : Bool)
    (hfv : c.evalF (fun k => (vars x gs).getD k false) = v)
    (hc0 : c0.st.aux = v :: (decCfg L D x).st.aux)
    {i : Nat} (h1 : oAux L D ≤ i) (h2 : i < cfgLen L D) :
    (dataPush L (oAux L D) c i).evalF (fun k => (vars x gs).getD k false)
      = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hi : oAux L D + (i - oAux L D) = i := by omega
  have hj : i - oAux L D < (L + 1) + L := by omega
  rw [← hi, encCfg_aux_field hj, hc0]
  exact dataPush_evalF (x := x) (gs := gs) (off := oAux L D)
    (w := (decCfg L D x).st.aux) (fun j' hj' => rowAuxField hrow hj')
    (by rw [hlen]; omega) hfv hj

/-- `aux := aux.tail`. -/
theorem auxPop_val (x : Word) (gs : List Gate) (L D : Nat) (hL : 1 ≤ L)
    (hrow : rowOK L D x = true) (c0 : Cfg)
    (hc0 : c0.st.aux = (decCfg L D x).st.aux.tail)
    {i : Nat} (h1 : oAux L D ≤ i) (h2 : i < cfgLen L D) :
    (dataPop L (oAux L D) i).evalF (fun k => (vars x gs).getD k false)
      = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨_, _, _, _, _, _, _, haux⟩ := wf_decCfg hrow
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hi : oAux L D + (i - oAux L D) = i := by omega
  have hj : i - oAux L D < (L + 1) + L := by omega
  rw [← hi, encCfg_aux_field hj, hc0]
  exact dataPop_evalF (L := L) hL (x := x) (gs := gs) (off := oAux L D)
    (w := (decCfg L D x).st.aux) (fun j' hj' => rowAuxField hrow hj')
    (by rw [hlen]; omega) (by omega) hj

/-- `aux := []`. -/
theorem auxZero_val (x : Word) (gs : List Gate) (L D : Nat)
    (_hrow : rowOK L D x = true) (c0 : Cfg) (hc0 : c0.st.aux = [])
    {i : Nat} (h1 : oAux L D ≤ i) (h2 : i < cfgLen L D) :
    (BVal.cst false).evalF (fun k => (vars x gs).getD k false)
      = (encCfg L D c0).getD i false := by
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hi : oAux L D + (i - oAux L D) = i := by omega
  have hj : i - oAux L D < (L + 1) + L := by omega
  rw [← hi, encCfg_aux_field hj, hc0]
  show false = (dataField L ([] : Word)).getD (i - oAux L D) false
  exact (dataField_nil L hj).symm

/-- `aux := input` (y la mitad `aux ← input` de `swapInAux`). -/
theorem auxCopy_val (x : Word) (gs : List Gate) (L D : Nat)
    (hrow : rowOK L D x = true) (c0 : Cfg) (hc0 : c0.st.aux = (decCfg L D x).st.input)
    {i : Nat} (h1 : oAux L D ≤ i) (h2 : i < cfgLen L D) :
    (BVal.bit (i - (oAux L D - oInp L D))).evalF (fun k => (vars x gs).getD k false)
      = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hi : oAux L D + (i - oAux L D) = i := by omega
  have hj : i - oAux L D < (L + 1) + L := by omega
  have hk : oAux L D + (i - oAux L D) - (oAux L D - oInp L D)
      = oInp L D + (i - oAux L D) := by omega
  rw [← hi, hk, encCfg_aux_field hj, hc0]
  show (vars x gs).getD (oInp L D + (i - oAux L D)) false
    = (dataField L (decCfg L D x).st.input).getD (i - oAux L D) false
  rw [vars_stable x gs (oInp L D + (i - oAux L D)) (by omega),
    rowGetD hrow (oInp L D + (i - oAux L D)), encCfg_inp_field hj]

/-- `wit := []`. -/
theorem witZero_val (x : Word) (gs : List Gate) (L D : Nat)
    (_hrow : rowOK L D x = true) (c0 : Cfg) (hc0 : c0.st.wit = [])
    {i : Nat} (h1 : oWit L D ≤ i) (h2 : i < oAux L D) :
    (BVal.cst false).evalF (fun k => (vars x gs).getD k false)
      = (encCfg L D c0).getD i false := by
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hi : oWit L D + (i - oWit L D) = i := by omega
  have hj : i - oWit L D < (L + 1) + L := by omega
  rw [← hi, encCfg_wit_field hj, hc0]
  show false = (dataField L ([] : Word)).getD (i - oWit L D) false
  exact (dataField_nil L hj).symm

/-- `wit := v :: wit`. -/
theorem witPush_val (x : Word) (gs : List Gate) (L D : Nat) (_hL : 1 ≤ L)
    (hrow : rowOK L D x = true) (c0 : Cfg) (c : BVal) (v : Bool)
    (hfv : c.evalF (fun k => (vars x gs).getD k false) = v)
    (hc0 : c0.st.wit = v :: (decCfg L D x).st.wit)
    {i : Nat} (h1 : oWit L D ≤ i) (h2 : i < oAux L D) :
    (dataPush L (oWit L D) c i).evalF (fun k => (vars x gs).getD k false)
      = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hi : oWit L D + (i - oWit L D) = i := by omega
  have hj : i - oWit L D < (L + 1) + L := by omega
  rw [← hi, encCfg_wit_field hj, hc0]
  exact dataPush_evalF (x := x) (gs := gs) (off := oWit L D)
    (w := (decCfg L D x).st.wit) (fun j' hj' => rowWitField hrow hj')
    (by rw [hlen]; omega) hfv hj

/-- La mitad `input ← aux` de `swapInAux`. -/
theorem inpSwap_val (x : Word) (gs : List Gate) (L D : Nat)
    (hrow : rowOK L D x = true) (c0 : Cfg) (hc0 : c0.st.input = (decCfg L D x).st.aux)
    {i : Nat} (h1 : oInp L D ≤ i) (h2 : i < oWit L D) :
    (BVal.bit (i + (oAux L D - oInp L D))).evalF (fun k => (vars x gs).getD k false)
      = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hi : oInp L D + (i - oInp L D) = i := by omega
  have hj : i - oInp L D < (L + 1) + L := by omega
  have hk : oInp L D + (i - oInp L D) + (oAux L D - oInp L D)
      = oAux L D + (i - oInp L D) := by omega
  rw [← hi, hk, encCfg_inp_field hj, hc0]
  show (vars x gs).getD (oAux L D + (i - oInp L D)) false
    = (dataField L (decCfg L D x).st.aux).getD (i - oInp L D) false
  rw [vars_stable x gs (oAux L D + (i - oInp L D)) (by omega),
    rowGetD hrow (oAux L D + (i - oInp L D)), encCfg_aux_field hj]

/-! ## 5. Zonas de cintas por operación -/

/-- Zona de cintas de `push` / `readBitPush` / `readBitNext`: el campo `aux` se desplaza. -/
def tapePush (L D : Nat) (c : BVal) : Nat → BVal :=
  fun i => if oAux L D ≤ i then dataPush L (oAux L D) c i else BVal.bit i

theorem tapePush_hi {L D : Nat} {c : BVal} {i : Nat} (h : oAux L D ≤ i) :
    tapePush L D c i = dataPush L (oAux L D) c i := by
  unfold tapePush; rw [ite_eq_left h]

theorem tapePush_lo {L D : Nat} {c : BVal} {i : Nat} (h : ¬ oAux L D ≤ i) :
    tapePush L D c i = BVal.bit i := by
  unfold tapePush; rw [ite_eq_right h]

/-- Zona de cintas de `pop`. -/
def tapePop (L D : Nat) : Nat → BVal :=
  fun i => if oAux L D ≤ i then dataPop L (oAux L D) i else BVal.bit i

theorem tapePop_hi {L D : Nat} {i : Nat} (h : oAux L D ≤ i) :
    tapePop L D i = dataPop L (oAux L D) i := by
  unfold tapePop; rw [ite_eq_left h]

theorem tapePop_lo {L D : Nat} {i : Nat} (h : ¬ oAux L D ≤ i) :
    tapePop L D i = BVal.bit i := by
  unfold tapePop; rw [ite_eq_right h]

/-- Zona de cintas de `clearAux`. -/
def tapeClearAux (L D : Nat) : Nat → BVal :=
  fun i => if oAux L D ≤ i then BVal.cst false else BVal.bit i

theorem tapeClearAux_hi {L D : Nat} {i : Nat} (h : oAux L D ≤ i) :
    tapeClearAux L D i = BVal.cst false := by
  unfold tapeClearAux; rw [ite_eq_left h]

theorem tapeClearAux_lo {L D : Nat} {i : Nat} (h : ¬ oAux L D ≤ i) :
    tapeClearAux L D i = BVal.bit i := by
  unfold tapeClearAux; rw [ite_eq_right h]

/-- Zona de cintas de `inputToAux`. -/
def tapeInpToAux (L D : Nat) : Nat → BVal :=
  fun i => if oAux L D ≤ i then BVal.bit (i - (oAux L D - oInp L D)) else BVal.bit i

theorem tapeInpToAux_hi {L D : Nat} {i : Nat} (h : oAux L D ≤ i) :
    tapeInpToAux L D i = BVal.bit (i - (oAux L D - oInp L D)) := by
  unfold tapeInpToAux; rw [ite_eq_left h]

theorem tapeInpToAux_lo {L D : Nat} {i : Nat} (h : ¬ oAux L D ≤ i) :
    tapeInpToAux L D i = BVal.bit i := by
  unfold tapeInpToAux; rw [ite_eq_right h]

/-- Zona de cintas de `swapInAux`: `input ← aux`, `wit` igual, `aux ← input`. -/
def tapeSwap (L D : Nat) : Nat → BVal :=
  fun i => if i < oWit L D then BVal.bit (i + (oAux L D - oInp L D))
    else if i < oAux L D then BVal.bit i
    else BVal.bit (i - (oAux L D - oInp L D))

theorem tapeSwap_inp {L D : Nat} {i : Nat} (h : i < oWit L D) :
    tapeSwap L D i = BVal.bit (i + (oAux L D - oInp L D)) := by
  unfold tapeSwap; rw [ite_eq_left h]

theorem tapeSwap_wit {L D : Nat} {i : Nat} (h1 : ¬ i < oWit L D) (h2 : i < oAux L D) :
    tapeSwap L D i = BVal.bit i := by
  unfold tapeSwap; rw [ite_eq_right h1, ite_eq_left h2]

theorem tapeSwap_aux {L D : Nat} {i : Nat} (h1 : ¬ i < oWit L D) (h2 : ¬ i < oAux L D) :
    tapeSwap L D i = BVal.bit (i - (oAux L D - oInp L D)) := by
  unfold tapeSwap; rw [ite_eq_right h1, ite_eq_right h2]

/-- Zona de cintas de `clearWit`. -/
def tapeClearWit (L D : Nat) : Nat → BVal :=
  fun i => if oWit L D ≤ i ∧ i < oAux L D then BVal.cst false else BVal.bit i

theorem tapeClearWit_hi {L D : Nat} {i : Nat} (h1 : oWit L D ≤ i) (h2 : i < oAux L D) :
    tapeClearWit L D i = BVal.cst false := by
  unfold tapeClearWit; rw [ite_eq_left ⟨h1, h2⟩]

theorem tapeClearWit_lo {L D : Nat} {i : Nat} (h : ¬ (oWit L D ≤ i ∧ i < oAux L D)) :
    tapeClearWit L D i = BVal.bit i := by
  unfold tapeClearWit; rw [ite_eq_right h]

/-- Zona de cintas de `witPrependOut`. -/
def tapePushWit (L D : Nat) (c : BVal) : Nat → BVal :=
  fun i => if oWit L D ≤ i ∧ i < oAux L D then dataPush L (oWit L D) c i else BVal.bit i

theorem tapePushWit_hi {L D : Nat} {c : BVal} {i : Nat} (h1 : oWit L D ≤ i)
    (h2 : i < oAux L D) : tapePushWit L D c i = dataPush L (oWit L D) c i := by
  unfold tapePushWit; rw [ite_eq_left ⟨h1, h2⟩]

theorem tapePushWit_lo {L D : Nat} {c : BVal} {i : Nat}
    (h : ¬ (oWit L D ≤ i ∧ i < oAux L D)) : tapePushWit L D c i = BVal.bit i := by
  unfold tapePushWit; rw [ite_eq_right h]

/-! ## 6. Las nueve ramas de cinta -/

/-- **Rama `doOp (push b)`**: `aux := b :: aux`. -/
theorem branch_push (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (b : Bool) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgZones L D zId zId zId zId (tapePush L D (BVal.cst b))))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgZones L D zId zId zId zId (tapePush L D (BVal.cst b))))).getD
          (x.length + gs.length + i) false
        = encBit L D (stepI (Instr.doOp (Op.push b)) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hcfg : cfgLen L D ≤ x.length + gs.length := by omega
  have h1pos : 1 ≤ x.length + gs.length := by omega
  let c0 : Cfg := stepI (Instr.doOp (Op.push b)) (decCfg L D x)
  refine branch_zones x gs hgs L D hrow c0 zId zId zId zId (tapePush L D (BVal.cst b))
    (fun i hi k hk => ?_) rfl (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
    (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · exact asgZones_fit zId zId zId zId (tapePush L D (BVal.cst b))
      (B := x.length + gs.length)
      ⟨fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => by
         by_cases ha : oAux L D ≤ j
         · rw [tapePush_hi ha]
           exact dataPush_bound (off := oAux L D) (B := x.length + gs.length)
             (by omega) (by omega) (zb_cst h1pos b)
         · rw [tapePush_lo ha]; exact zb_bit h2 hcfg⟩ hlen hcfg (Nat.le_refl _) hi hk
  · exact zone_cs_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_rd_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_wr_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_fl_bit x gs L D hrow (c0 := c0) rfl rfl rfl h1 h2
  · by_cases hw : i < oWit L D
    · rw [tapePush_lo (by omega)]; exact zone_inp_bit x gs L D hrow (c0 := c0) rfl h1 hw
    · by_cases hwi : i < oAux L D
      · rw [tapePush_lo (by omega)]
        exact zone_wit_bit x gs L D hrow (c0 := c0) rfl (by omega) hwi
      · rw [tapePush_hi (by omega)]
        exact auxPush_val x gs L D hL hrow c0 (BVal.cst b) b rfl rfl (by omega) h2

/-- **Rama `doOp pop`**: `aux := aux.tail`. -/
theorem branch_pop (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgZones L D zId zId zId zId (tapePop L D)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgZones L D zId zId zId zId (tapePop L D)))).getD
          (x.length + gs.length + i) false
        = encBit L D (stepI (Instr.doOp Op.pop) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hcfg : cfgLen L D ≤ x.length + gs.length := by omega
  let c0 : Cfg := stepI (Instr.doOp Op.pop) (decCfg L D x)
  refine branch_zones x gs hgs L D hrow c0 zId zId zId zId (tapePop L D)
    (fun i hi k hk => ?_) rfl (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
    (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · exact asgZones_fit zId zId zId zId (tapePop L D) (B := x.length + gs.length)
      ⟨fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => by
         by_cases ha : oAux L D ≤ j
         · rw [tapePop_hi ha]
           exact dataPop_bound (off := oAux L D) (B := x.length + gs.length)
             (by omega) (by omega)
         · rw [tapePop_lo ha]; exact zb_bit h2 hcfg⟩ hlen hcfg (Nat.le_refl _) hi hk
  · exact zone_cs_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_rd_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_wr_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_fl_bit x gs L D hrow (c0 := c0) rfl rfl rfl h1 h2
  · by_cases hw : i < oWit L D
    · rw [tapePop_lo (by omega)]; exact zone_inp_bit x gs L D hrow (c0 := c0) rfl h1 hw
    · by_cases hwi : i < oAux L D
      · rw [tapePop_lo (by omega)]
        exact zone_wit_bit x gs L D hrow (c0 := c0) rfl (by omega) hwi
      · rw [tapePop_hi (by omega)]
        exact auxPop_val x gs L D hL hrow c0 rfl (by omega) h2

/-- **Rama `doOp clearAux`**: `aux := []`. -/
theorem branch_clearAux (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgZones L D zId zId zId zId (tapeClearAux L D)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgZones L D zId zId zId zId (tapeClearAux L D)))).getD
          (x.length + gs.length + i) false
        = encBit L D (stepI (Instr.doOp Op.clearAux) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hcfg : cfgLen L D ≤ x.length + gs.length := by omega
  have h1pos : 1 ≤ x.length + gs.length := by omega
  let c0 : Cfg := stepI (Instr.doOp Op.clearAux) (decCfg L D x)
  refine branch_zones x gs hgs L D hrow c0 zId zId zId zId (tapeClearAux L D)
    (fun i hi k hk => ?_) rfl (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
    (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · exact asgZones_fit zId zId zId zId (tapeClearAux L D) (B := x.length + gs.length)
      ⟨fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => by
         by_cases ha : oAux L D ≤ j
         · rw [tapeClearAux_hi ha]; exact zb_cst h1pos false
         · rw [tapeClearAux_lo ha]; exact zb_bit h2 hcfg⟩ hlen hcfg (Nat.le_refl _) hi hk
  · exact zone_cs_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_rd_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_wr_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_fl_bit x gs L D hrow (c0 := c0) rfl rfl rfl h1 h2
  · by_cases hw : i < oWit L D
    · rw [tapeClearAux_lo (by omega)]; exact zone_inp_bit x gs L D hrow (c0 := c0) rfl h1 hw
    · by_cases hwi : i < oAux L D
      · rw [tapeClearAux_lo (by omega)]
        exact zone_wit_bit x gs L D hrow (c0 := c0) rfl (by omega) hwi
      · rw [tapeClearAux_hi (by omega)]
        exact auxZero_val x gs L D hrow c0 rfl (by omega) h2

/-- **Rama `doOp inputToAux`**: `aux := input`. -/
theorem branch_inputToAux (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgZones L D zId zId zId zId (tapeInpToAux L D)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgZones L D zId zId zId zId (tapeInpToAux L D)))).getD
          (x.length + gs.length + i) false
        = encBit L D (stepI (Instr.doOp Op.inputToAux) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hcfg : cfgLen L D ≤ x.length + gs.length := by omega
  let c0 : Cfg := stepI (Instr.doOp Op.inputToAux) (decCfg L D x)
  refine branch_zones x gs hgs L D hrow c0 zId zId zId zId (tapeInpToAux L D)
    (fun i hi k hk => ?_) rfl (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
    (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · refine asgZones_fit zId zId zId zId (tapeInpToAux L D) (B := x.length + gs.length)
      ⟨fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => ?_⟩ hlen hcfg (Nat.le_refl _) hi hk
    by_cases ha : oAux L D ≤ j
    · rw [tapeInpToAux_hi ha]
      show j - (oAux L D - oInp L D) < x.length + gs.length
      omega
    · rw [tapeInpToAux_lo ha]; exact zb_bit h2 hcfg
  · exact zone_cs_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_rd_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_wr_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_fl_bit x gs L D hrow (c0 := c0) rfl rfl rfl h1 h2
  · by_cases hw : i < oWit L D
    · rw [tapeInpToAux_lo (by omega)]; exact zone_inp_bit x gs L D hrow (c0 := c0) rfl h1 hw
    · by_cases hwi : i < oAux L D
      · rw [tapeInpToAux_lo (by omega)]
        exact zone_wit_bit x gs L D hrow (c0 := c0) rfl (by omega) hwi
      · rw [tapeInpToAux_hi (by omega)]
        exact auxCopy_val x gs L D hrow c0 rfl (by omega) h2

/-- **Rama `doOp swapInAux`**: `input ↔ aux`. -/
theorem branch_swapInAux (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgZones L D zId zId zId zId (tapeSwap L D)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgZones L D zId zId zId zId (tapeSwap L D)))).getD
          (x.length + gs.length + i) false
        = encBit L D (stepI (Instr.doOp Op.swapInAux) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hcfg : cfgLen L D ≤ x.length + gs.length := by omega
  let c0 : Cfg := stepI (Instr.doOp Op.swapInAux) (decCfg L D x)
  refine branch_zones x gs hgs L D hrow c0 zId zId zId zId (tapeSwap L D)
    (fun i hi k hk => ?_) rfl (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
    (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · refine asgZones_fit zId zId zId zId (tapeSwap L D) (B := x.length + gs.length)
      ⟨fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => ?_⟩ hlen hcfg (Nat.le_refl _) hi hk
    by_cases ha : j < oWit L D
    · rw [tapeSwap_inp ha]
      show j + (oAux L D - oInp L D) < x.length + gs.length
      omega
    · by_cases hb : j < oAux L D
      · rw [tapeSwap_wit ha hb]; exact zb_bit h2 hcfg
      · rw [tapeSwap_aux ha hb]
        show j - (oAux L D - oInp L D) < x.length + gs.length
        omega
  · exact zone_cs_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_rd_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_wr_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_fl_bit x gs L D hrow (c0 := c0) rfl rfl rfl h1 h2
  · by_cases hw : i < oWit L D
    · rw [tapeSwap_inp hw]
      exact inpSwap_val x gs L D hrow c0 rfl h1 hw
    · by_cases hwi : i < oAux L D
      · rw [tapeSwap_wit hw hwi]
        exact zone_wit_bit x gs L D hrow (c0 := c0) rfl (by omega) hwi
      · rw [tapeSwap_aux hw hwi]
        exact auxCopy_val x gs L D hrow c0 rfl (by omega) h2

/-- **Rama `doOp clearWit`**: `wit := []`, `wread := 0`. -/
theorem branch_clearWit (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgZones L D zId zId zZero zId (tapeClearWit L D)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgZones L D zId zId zZero zId (tapeClearWit L D)))).getD
          (x.length + gs.length + i) false
        = encBit L D (stepI (Instr.doOp Op.clearWit) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hcfg : cfgLen L D ≤ x.length + gs.length := by omega
  have h1pos : 1 ≤ x.length + gs.length := by omega
  let c0 : Cfg := stepI (Instr.doOp Op.clearWit) (decCfg L D x)
  refine branch_zones x gs hgs L D hrow c0 zId zId zZero zId (tapeClearWit L D)
    (fun i hi k hk => ?_) rfl (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
    (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · refine asgZones_fit zId zId zZero zId (tapeClearWit L D) (B := x.length + gs.length)
      ⟨fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => zb_cst h1pos false, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => ?_⟩ hlen hcfg (Nat.le_refl _) hi hk
    by_cases ha : oWit L D ≤ j ∧ j < oAux L D
    · rw [tapeClearWit_hi ha.1 ha.2]; exact zb_cst h1pos false
    · rw [tapeClearWit_lo ha]; exact zb_bit h2 hcfg
  · exact zone_cs_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_rd_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_wr_zero x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_fl_bit x gs L D hrow (c0 := c0) rfl rfl rfl h1 h2
  · by_cases hw : i < oWit L D
    · rw [tapeClearWit_lo (by omega)]
      exact zone_inp_bit x gs L D hrow (c0 := c0) rfl h1 hw
    · by_cases hwi : i < oAux L D
      · rw [tapeClearWit_hi (by omega : oWit L D ≤ i) hwi]
        exact witZero_val x gs L D hrow c0 rfl (by omega) hwi
      · rw [tapeClearWit_lo (by omega)]
        exact zone_aux_bit x gs L D hrow (c0 := c0) rfl (by omega) h2

/-- **Rama `doOp witPrependOut`**: `wit := out :: wit`, `wread := 0`. -/
theorem branch_witPrependOut (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgZones L D zId zId zZero zId (tapePushWit L D (BVal.bit (oFl L D)))))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgZones L D zId zId zZero zId (tapePushWit L D (BVal.bit (oFl L D)))))).getD
          (x.length + gs.length + i) false
        = encBit L D (stepI (Instr.doOp Op.witPrependOut) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hcfg : cfgLen L D ≤ x.length + gs.length := by omega
  have h1pos : 1 ≤ x.length + gs.length := by omega
  let c0 : Cfg := stepI (Instr.doOp Op.witPrependOut) (decCfg L D x)
  refine branch_zones x gs hgs L D hrow c0 zId zId zZero zId
    (tapePushWit L D (BVal.bit (oFl L D)))
    (fun i hi k hk => ?_) rfl (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
    (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · refine asgZones_fit zId zId zZero zId (tapePushWit L D (BVal.bit (oFl L D)))
      (B := x.length + gs.length)
      ⟨fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => zb_cst h1pos false, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => ?_⟩ hlen hcfg (Nat.le_refl _) hi hk
    by_cases ha : oWit L D ≤ j ∧ j < oAux L D
    · rw [tapePushWit_hi ha.1 ha.2]
      exact dataPush_bound (off := oWit L D) (B := x.length + gs.length)
        (by omega) (by omega) (zb_bit (by omega) hcfg)
    · rw [tapePushWit_lo ha]; exact zb_bit h2 hcfg
  · exact zone_cs_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_rd_bit x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_wr_zero x gs L D hrow (c0 := c0) rfl h1 h2
  · exact zone_fl_bit x gs L D hrow (c0 := c0) rfl rfl rfl h1 h2
  · by_cases hw : i < oWit L D
    · rw [tapePushWit_lo (by omega)]
      exact zone_inp_bit x gs L D hrow (c0 := c0) rfl h1 hw
    · by_cases hwi : i < oAux L D
      · rw [tapePushWit_hi (by omega : oWit L D ≤ i) hwi]
        exact witPush_val x gs L D hL hrow c0 (BVal.bit (oFl L D)) (decCfg L D x).st.out
          (bit_out_evalF x gs L D hrow) rfl (by omega) hwi
      · rw [tapePushWit_lo (by omega)]
        exact zone_aux_bit x gs L D hrow (c0 := c0) rfl (by omega) h2

/-- **Rama `doOp readBitPush`**: `aux := input.getD read :: aux` (con el bloque de lectura
del mux delante). -/
theorem branch_readBitPush (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
        ++ asgGates (cfgLen L D) (asgZones L D zId zId zId zId
            (tapePush L D (BVal.bit (readVar L (x.length + gs.length))))))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
          ++ asgGates (cfgLen L D) (asgZones L D zId zId zId zId
            (tapePush L D (BVal.bit (readVar L (x.length + gs.length))))))).getD
          (x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
            (x.length + gs.length)).length + i) false
        = encBit L D (stepI (Instr.doOp Op.readBitPush) (decCfg L D x)) i := by
  have hr := readInp_val x gs hgs L D hL hrow
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hgl : (readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)).length
      = 4 * (L + 1) + 1 := readGates_length L _ _ _ (by omega)
  have hbase : x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
      (x.length + gs.length)).length = readVar L (x.length + gs.length) + 1 := by
    rw [List.length_append, hgl, readVar]; omega
  have hcfg : cfgLen L D ≤ x.length + (gs ++ readGates L (oRd L D)
      (oInp L D + (L + 1)) (x.length + gs.length)).length := by omega
  have hrv : readVar L (x.length + gs.length)
      < x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
        (x.length + gs.length)).length := by omega
  let c0 : Cfg := stepI (Instr.doOp Op.readBitPush) (decCfg L D x)
  refine branch_zones x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
      (x.length + gs.length)) hr.1 L D hrow c0 zId zId zId zId
      (tapePush L D (BVal.bit (readVar L (x.length + gs.length))))
      (fun i hi k hk => ?_) rfl (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
      (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · refine asgZones_fit zId zId zId zId (tapePush L D (BVal.bit (readVar L (x.length + gs.length))))
      (B := x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
        (x.length + gs.length)).length)
      ⟨fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => ?_⟩ hlen hcfg (Nat.le_refl _) hi hk
    by_cases ha : oAux L D ≤ j
    · rw [tapePush_hi ha]
      refine dataPush_bound (off := oAux L D) (by omega) (by omega) ?_
      exact hrv
    · rw [tapePush_lo ha]; exact zb_bit h2 hcfg
  · exact zone_cs_bit x _ L D hrow (c0 := c0) rfl h1 h2
  · exact zone_rd_bit x _ L D hrow (c0 := c0) rfl h1 h2
  · exact zone_wr_bit x _ L D hrow (c0 := c0) rfl h1 h2
  · exact zone_fl_bit x _ L D hrow (c0 := c0) rfl rfl rfl h1 h2
  · by_cases hw : i < oWit L D
    · rw [tapePush_lo (by omega)]; exact zone_inp_bit x _ L D hrow (c0 := c0) rfl h1 hw
    · by_cases hwi : i < oAux L D
      · rw [tapePush_lo (by omega)]
        exact zone_wit_bit x _ L D hrow (c0 := c0) rfl (by omega) hwi
      · rw [tapePush_hi (by omega)]
        exact auxPush_val x _ L D hL hrow c0 (BVal.bit (readVar L (x.length + gs.length)))
          ((decCfg L D x).st.input.getD (decCfg L D x).st.read false) hr.2 rfl (by omega) h2

/-- **Rama `doOp readBitNext`**: `aux := input.getD read :: aux` y `read := read + 1`. -/
theorem branch_readBitNext (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hL : 1 ≤ L) (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
        ++ asgGates (cfgLen L D) (asgZones L D zId (fun i => shiftBit (oRd L D) i) zId zId
            (tapePush L D (BVal.bit (readVar L (x.length + gs.length))))))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
          ++ asgGates (cfgLen L D) (asgZones L D zId (fun i => shiftBit (oRd L D) i) zId zId
            (tapePush L D (BVal.bit (readVar L (x.length + gs.length))))))).getD
          (x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
            (x.length + gs.length)).length + i) false
        = encBit L D (stepI (Instr.doOp Op.readBitNext) (decCfg L D x)) i := by
  have hr := readInp_val x gs hgs L D hL hrow
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hgl : (readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)).length
      = 4 * (L + 1) + 1 := readGates_length L _ _ _ (by omega)
  have hbase : x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
      (x.length + gs.length)).length = readVar L (x.length + gs.length) + 1 := by
    rw [List.length_append, hgl, readVar]; omega
  have hcfg : cfgLen L D ≤ x.length + (gs ++ readGates L (oRd L D)
      (oInp L D + (L + 1)) (x.length + gs.length)).length := by omega
  have hrv : readVar L (x.length + gs.length)
      < x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
        (x.length + gs.length)).length := by omega
  let c0 : Cfg := stepI (Instr.doOp Op.readBitNext) (decCfg L D x)
  refine branch_zones x (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
      (x.length + gs.length)) hr.1 L D hrow c0 zId (fun i => shiftBit (oRd L D) i) zId zId
      (tapePush L D (BVal.bit (readVar L (x.length + gs.length))))
      (fun i hi k hk => ?_) rfl (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
      (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · refine asgZones_fit zId (fun i => shiftBit (oRd L D) i) zId zId
      (tapePush L D (BVal.bit (readVar L (x.length + gs.length))))
      (B := x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
        (x.length + gs.length)).length)
      ⟨fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => ?_,
       fun j h1 h2 => zb_bit (by omega) hcfg, fun j h1 h2 => zb_bit (by omega) hcfg,
       fun j h1 h2 => ?_⟩ hlen hcfg (Nat.le_refl _) hi hk
    · have hb := shiftBit_boundget (oRd L D) j
      show (shiftBit (oRd L D) j).bound <
        x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
          (x.length + gs.length)).length
      omega
    · by_cases ha : oAux L D ≤ j
      · rw [tapePush_hi ha]
        refine dataPush_bound (off := oAux L D) (by omega) (by omega) ?_
        exact hrv
      · rw [tapePush_lo ha]; exact zb_bit h2 hcfg
  · exact zone_cs_bit x _ L D hrow (c0 := c0) rfl h1 h2
  · show (shiftBit (oRd L D) i).evalF (fun k => (vars x (gs ++ readGates L (oRd L D)
        (oInp L D + (L + 1)) (x.length + gs.length))).getD k false) = _
    rw [BVal.evalF_vars x _ (shiftBit (oRd L D) i) (by
      have hb := shiftBit_boundget (oRd L D) i
      omega)]
    exact rowRd_shift hrow c0 rfl h1 h2
  · exact zone_wr_bit x _ L D hrow (c0 := c0) rfl h1 h2
  · exact zone_fl_bit x _ L D hrow (c0 := c0) rfl rfl rfl h1 h2
  · by_cases hw : i < oWit L D
    · rw [tapePush_lo (by omega)]; exact zone_inp_bit x _ L D hrow (c0 := c0) rfl h1 hw
    · by_cases hwi : i < oAux L D
      · rw [tapePush_lo (by omega)]
        exact zone_wit_bit x _ L D hrow (c0 := c0) rfl (by omega) hwi
      · rw [tapePush_hi (by omega)]
        exact auxPush_val x _ L D hL hrow c0 (BVal.bit (readVar L (x.length + gs.length)))
          ((decCfg L D x).st.input.getD (decCfg L D x).st.read false) hr.2 rfl (by omega) h2

/-! ## 7. `WF` y desbordamiento -/

/-- `push` conserva `WF` si hay sitio en `aux` (`|aux| + 1 ≤ L`). -/
theorem wf_push {L D : Nat} {c : Cfg} {b : Bool} (h : WF L D c) (hpc : c.pc + 1 ≤ L)
    (haux : c.st.aux.length + 1 ≤ L) :
    WF L D (stepI (Instr.doOp (Op.push b)) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  refine ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, ?_⟩
  show (b :: c.st.aux).length ≤ L
  simp only [List.length_cons]
  omega

/-- **El desbordamiento**: si `|aux| = L`, el `push` sale de `WF` (y la fila siguiente ya
no es válida: es el único punto donde una rama de cinta no preserva `WF`). -/
theorem wf_push_desborda {L D : Nat} {c : Cfg} {b : Bool} (haux : c.st.aux.length = L) :
    ¬ WF L D (stepI (Instr.doOp (Op.push b)) c) := by
  intro h
  have h' : (b :: c.st.aux).length ≤ L := h.2.2.2.2.2.2.2
  simp only [List.length_cons] at h'
  omega

/-- `pop` conserva `WF`. -/
theorem wf_pop {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.pop) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  refine ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, ?_⟩
  show c.st.aux.tail.length ≤ L
  rw [length_tail_word]
  omega

/-- `clearAux` conserva `WF`. -/
theorem wf_clearAux {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.clearAux) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  refine ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, ?_⟩
  show ([] : Word).length ≤ L
  simp

/-- `inputToAux` conserva `WF`. -/
theorem wf_inputToAux {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.inputToAux) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hinp⟩

/-- `swapInAux` conserva `WF` (intercambia las dos cotas de cinta). -/
theorem wf_swapInAux {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.swapInAux) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hax, hwit, hinp⟩

/-- `clearWit` conserva `WF`. -/
theorem wf_clearWit {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.clearWit) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  refine ⟨hpc, hcs, hmem, hrd, ?_, hinp, ?_, hax⟩
  · show 0 ≤ L; omega
  · show ([] : Word).length ≤ L; simp

/-- `witPrependOut` conserva `WF` si hay sitio en `wit` (`|wit| + 1 ≤ L`). -/
theorem wf_witPrependOut {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L)
    (hwit : c.st.wit.length + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.witPrependOut) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit', hax⟩ := h
  refine ⟨hpc, hcs, hmem, hrd, ?_, hinp, hwit, hax⟩
  show 0 ≤ L; omega

/-- `readBitPush` conserva `WF` si hay sitio en `aux`. -/
theorem wf_readBitPush {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L)
    (haux : c.st.aux.length + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.readBitPush) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  refine ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, ?_⟩
  show (c.st.input.getD c.st.read false :: c.st.aux).length ≤ L
  simp only [List.length_cons]
  omega

/-! ## 8. No vacuidad: instancias sobre la fila de juguete -/

/-- **Instancia de `branch_pop`**: en la fila de juguete (`L = 2`, `D = 1`) la cinta `aux`
es `[false, true]`; tras `pop` es `[true]`, así que el primer bit del contenido
(`oAux + (L+1)`) vale `true`. -/
example : (vars (encCfg 2 1 exCfg)
      (([] : List Gate) ++ asgGates (cfgLen 2 1)
        (asgZones 2 1 zId zId zId zId (tapePop 2 1)))).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + (oAux 2 1 + 3)) false = true := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_pop (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 (by decide) hrow).2
    (oAux 2 1 + 3) (by decide : oAux 2 1 + 3 < cfgLen 2 1)
  rw [h]
  have hbit : encBit 2 1 (stepI (Instr.doOp Op.pop) (decCfg 2 1 (encCfg 2 1 exCfg)))
      (oAux 2 1 + 3) = true := by
    have e : oAux 2 1 + 3 = oAux 2 1 + (2 + 1) + 0 := by omega
    rw [e, ← encCfg_getD (c := stepI (Instr.doOp Op.pop) (decCfg 2 1 (encCfg 2 1 exCfg)))
      (by decide : oAux 2 1 + (2 + 1) + 0 < cfgLen 2 1),
      encCfg_aux_bit (i := 0) (by decide : (0 : Nat) < 2), decCfg_enc exCfg_wf]
    rfl
  exact hbit

/-- **Instancia de `branch_witPrependOut`**: `wit = []` y `out = true`, así que tras
`witPrependOut` la longitud de `wit` es `1` (su primer bit unario, en `oWit`, es `true`). -/
example : (vars (encCfg 2 1 exCfg)
      (([] : List Gate) ++ asgGates (cfgLen 2 1)
        (asgZones 2 1 zId zId zZero zId (tapePushWit 2 1 (BVal.bit (oFl 2 1)))))).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + oWit 2 1) false = true := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_witPrependOut (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 (by decide)
    hrow).2 (oWit 2 1) (by decide : oWit 2 1 < cfgLen 2 1)
  rw [h]
  have hbit : encBit 2 1 (stepI (Instr.doOp Op.witPrependOut) (decCfg 2 1 (encCfg 2 1 exCfg)))
      (oWit 2 1) = true := by
    have e : oWit 2 1 = oWit 2 1 + 0 := rfl
    rw [e, ← encCfg_getD (c := stepI (Instr.doOp Op.witPrependOut)
        (decCfg 2 1 (encCfg 2 1 exCfg))) (by decide : oWit 2 1 + 0 < cfgLen 2 1),
      encCfg_wit_len (i := 0) (by decide : (0 : Nat) < 2 + 1), decCfg_enc exCfg_wf]
    rfl
  exact hbit

/-- **Instancia de `branch_push` en el desbordamiento**: en la fila de juguete
`aux = [false, true]` y `L = 2`, así que `push true` da `aux = [true, false, true]` con
`|aux| = 3 > L`: la configuración siguiente **no** es `WF` (`wf_push_desborda`), y sin
embargo la rama calcula sus bits exactos: el tope del unario de longitud (`oAux + L`) vale
`true`, que es justo lo que `topZero` prohíbe en una fila válida. -/
example : (vars (encCfg 2 1 exCfg)
      (([] : List Gate) ++ asgGates (cfgLen 2 1)
        (asgZones 2 1 zId zId zId zId (tapePush 2 1 (BVal.cst true))))).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + (oAux 2 1 + 2)) false = true := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_push (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 (by decide) true
    hrow).2 (oAux 2 1 + 2) (by decide : oAux 2 1 + 2 < cfgLen 2 1)
  rw [h]
  have hbit : encBit 2 1 (stepI (Instr.doOp (Op.push true)) (decCfg 2 1 (encCfg 2 1 exCfg)))
      (oAux 2 1 + 2) = true := by
    rw [← encCfg_getD (c := stepI (Instr.doOp (Op.push true)) (decCfg 2 1 (encCfg 2 1 exCfg)))
        (by decide : oAux 2 1 + 2 < cfgLen 2 1),
      encCfg_aux_len (i := 2) (by decide : (2 : Nat) < 2 + 1), decCfg_enc exCfg_wf]
    rfl
  exact hbit

end Riveros.Cx
