import Riveros.BranchControl

/-!
# P14.4 (etapa 4b-4, trancha 4, parte 2) — `enter` y la aritmética unaria de la pila

La parte 1 (`BranchControl.lean`) cerró la rama `br`. Esta parte cierra `enter`:

* `Instr.enter 0 e` — salto a `e` (contador constante, pila intacta);
* `Instr.enter k e` con `k ≥ 1` — `pc ↦ pc+1` y `k` se **apila** en la pila `cs`.

## Lo nuevo

La pila ocupa dos campos de la fila: la longitud `|cs|` en unario (`D+1` bits en
`[oCsN, oCs)`) y `D` celdas unarias de `L+1` bits en `[oCs, oRd)`. Apilar `k` es:

- **campo de longitud**: `|cs| ↦ |cs|+1`, que es `shiftBit` (`[i-oCsN < |cs|+1]`);
- **celdas**: la celda `0` pasa a ser el unario de `k` y la celda `j ≥ 1` copia el bit
  anterior (`i ↦ i-(L+1)`).

`csPushZone` es esa zona; **`csPushZone_val`** demuestra el valor bit a bit contra
`encCfg c0` (con `c0.cs = k :: cs`), y `csPushZone_bound` acota sus referencias.

## Secciones

1. **`asgZonesT`**: marco por zonas con el `pc` en `Gate` (lo pide `enterB`).
2. **`zone_st` / `zone_id`**: una zona intacta conserva sus bits.
3. **`csPushZone`**, `csPushZone_bound`, **`csPushZone_val`**: apilar en la pila.
4. **`asgJump`** y **`branch_jump`**: rama «salto a `e`» (contador constante).
5. **`asgEnterK`** y **`branch_enter`**: la rama `enter k` con `k ≥ 1`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Fuente: P14.4 etapa 4b-4
(plan `docs/PLAN_PRUEBAS_LEAN.md`).
-/

namespace Riveros.Cx

/-! ## 1. Marco por zonas con el `pc` en `Gate` -/

/-- Las cinco zonas (sin el contador): pila `[L+1, oRd)`, `read`, `wread`, banderas y
cintas; el resto, identidad. -/
def asgZonesB (L D : Nat) (fcs frd fwr ffl fta : Nat → BVal) (i : Nat) : BVal :=
  if i < oRd L D then fcs i
  else if i < oWrd L D then frd i
  else if i < oFl L D then fwr i
  else if i < oInp L D then ffl i
  else if i < cfgLen L D then fta i
  else BVal.bit i

/-- Marco por zonas con la zona del contador `[0, L+1)` dada por una `Gate` arbitraria. -/
def asgZonesT (L D : Nat) (fpc : Nat → Gate) (fcs frd fwr ffl fta : Nat → BVal)
    (i : Nat) : Gate :=
  if i < L + 1 then fpc i else (asgZonesB L D fcs frd fwr ffl fta i).gate

theorem asgZonesT_pc {L D : Nat} (fpc : Nat → Gate) (fcs frd fwr ffl fta : Nat → BVal)
    {i : Nat} (h : i < L + 1) :
    asgZonesT L D fpc fcs frd fwr ffl fta i = fpc i := by
  unfold asgZonesT; rw [ite_eq_left h]

theorem asgZonesT_cs {L D : Nat} (fpc : Nat → Gate) (fcs frd fwr ffl fta : Nat → BVal)
    {i : Nat} (h1 : oCsN L D ≤ i) (h2 : i < oRd L D) :
    asgZonesT L D fpc fcs frd fwr ffl fta i = (fcs i).gate := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgZonesT asgZonesB
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_left h2]

theorem asgZonesT_rd {L D : Nat} (fpc : Nat → Gate) (fcs frd fwr ffl fta : Nat → BVal)
    {i : Nat} (h1 : oRd L D ≤ i) (h2 : i < oWrd L D) :
    asgZonesT L D fpc fcs frd fwr ffl fta i = (frd i).gate := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgZonesT asgZonesB
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_right (by omega : ¬ i < oRd L D),
    ite_eq_left h2]

theorem asgZonesT_wr {L D : Nat} (fpc : Nat → Gate) (fcs frd fwr ffl fta : Nat → BVal)
    {i : Nat} (h1 : oWrd L D ≤ i) (h2 : i < oFl L D) :
    asgZonesT L D fpc fcs frd fwr ffl fta i = (fwr i).gate := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgZonesT asgZonesB
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_right (by omega : ¬ i < oRd L D),
    ite_eq_right (by omega : ¬ i < oWrd L D), ite_eq_left h2]

theorem asgZonesT_fl {L D : Nat} (fpc : Nat → Gate) (fcs frd fwr ffl fta : Nat → BVal)
    {i : Nat} (h1 : oFl L D ≤ i) (h2 : i < oInp L D) :
    asgZonesT L D fpc fcs frd fwr ffl fta i = (ffl i).gate := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgZonesT asgZonesB
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_right (by omega : ¬ i < oRd L D),
    ite_eq_right (by omega : ¬ i < oWrd L D), ite_eq_right (by omega : ¬ i < oFl L D),
    ite_eq_left h2]

theorem asgZonesT_tape {L D : Nat} (fpc : Nat → Gate) (fcs frd fwr ffl fta : Nat → BVal)
    {i : Nat} (h1 : oInp L D ≤ i) (h2 : i < cfgLen L D) :
    asgZonesT L D fpc fcs frd fwr ffl fta i = (fta i).gate := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgZonesT asgZonesB
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_right (by omega : ¬ i < oRd L D),
    ite_eq_right (by omega : ¬ i < oWrd L D), ite_eq_right (by omega : ¬ i < oFl L D),
    ite_eq_right (by omega : ¬ i < oInp L D), ite_eq_left h2]

/-! ## 2. Una zona intacta conserva sus bits -/

/-- Si el estado no cambia, los bits fuera del contador y de la pila coinciden. -/
theorem zone_st {L D : Nat} {x : Word} {gs : List Gate} {c0 : Cfg} (hrow : rowOK L D x = true)
    (hst : c0.st = (decCfg L D x).st) {i : Nat} (hi : i < cfgLen L D) (hlo : oRd L D ≤ i) :
    (BVal.bit i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  show (vars x gs).getD i false = (encCfg L D c0).getD i false
  rw [vars_stable x gs i (by omega), rowGetD hrow i]
  by_cases h1 : i < oWrd L D
  · exact encCfg_stable_rd (c := decCfg L D x) (c' := c0) (by rw [hst]) hlo h1
  · by_cases h2 : i < oFl L D
    · exact encCfg_stable_wrd (c := decCfg L D x) (c' := c0) (by rw [hst]) (by omega) h2
    · by_cases h3 : i < oInp L D
      · rw [encCfg_flag_bit (c := decCfg L D x) (by omega) h3,
          encCfg_flag_bit (c := c0) (by omega) h3, hst]
      · exact encCfg_stable_tape (c := decCfg L D x) (c' := c0) (by rw [hst]) (by rw [hst])
          (by rw [hst]) (by omega) hi

/-- Si la pila y el estado no cambian, todos los bits fuera del contador coinciden. -/
theorem zone_id {L D : Nat} {x : Word} {gs : List Gate} {c0 : Cfg} (hrow : rowOK L D x = true)
    (hcs : c0.cs = (decCfg L D x).cs) (hst : c0.st = (decCfg L D x).st)
    {i : Nat} (hi : i < cfgLen L D) (hlo : oCsN L D ≤ i) :
    (BVal.bit i).evalF (fun k => (vars x gs).getD k false) = (encCfg L D c0).getD i false := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  show (vars x gs).getD i false = (encCfg L D c0).getD i false
  rw [vars_stable x gs i (by omega), rowGetD hrow i]
  by_cases h1 : i < oRd L D
  · exact encCfg_stable_cs (c := decCfg L D x) (c' := c0) (by rw [hcs]) hlo h1
  · by_cases h2 : i < oWrd L D
    · exact encCfg_stable_rd (c := decCfg L D x) (c' := c0) (by rw [hst]) (by omega) h2
    · by_cases h3 : i < oFl L D
      · exact encCfg_stable_wrd (c := decCfg L D x) (c' := c0) (by rw [hst]) (by omega) h3
      · by_cases h4 : i < oInp L D
        · rw [encCfg_flag_bit (c := decCfg L D x) (by omega) h4,
            encCfg_flag_bit (c := c0) (by omega) h4, hst]
        · exact encCfg_stable_tape (c := decCfg L D x) (c' := c0) (by rw [hst]) (by rw [hst])
            (by rw [hst]) (by omega) hi

/-! ## 3. Apilar en la pila: `csPushZone` -/

/-- Zona de la pila tras apilar en la cabeza: el campo de longitud se desplaza
(`|cs| ↦ |cs|+1`) y las celdas también: la celda 0 la da `g` (en las posiciones
`oCs+t`), la celda `j ≥ 1` copia el bit `i-(L+1)`. -/
def csPushZone (L D : Nat) (g : Nat → BVal) (i : Nat) : BVal :=
  if i < oCs L D then shiftBit (oCsN L D) i
  else if i < oCs L D + (L + 1) then g i
  else BVal.bit (i - (L + 1))

/-- Cota de las referencias de `csPushZone`. -/
theorem csPushZone_bound {L D : Nat} {g : Nat → BVal} {i B : Nat}
    (hi : i < oRd L D) (hB : cfgLen L D ≤ B)
    (hg : ∀ j, oCs L D ≤ j → j < oCs L D + (L + 1) → (g j).bound < B) :
    (csPushZone L D g i).bound < B := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  unfold csPushZone
  by_cases h1 : i < oCs L D
  · rw [ite_eq_left h1]
    have h := shiftBit_boundget (oCsN L D) i
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : i < oCs L D + (L + 1)
    · rw [ite_eq_left h2]
      exact hg i (by omega) h2
    · rw [ite_eq_right h2]
      show i - (L + 1) < B
      omega

/-- **Valor de `csPushZone`**: si `c0.cs = k :: cs` (y `c0.cs.length = cs.length + 1 ≤ D`), la
zona de la pila de `c0` es la de `csPushZone`, donde `g` da el unario de `k`. -/
theorem csPushZone_val {L D : Nat} {x : Word} {gs : List Gate} {g : Nat → BVal} {c0 : Cfg}
    (hrow : rowOK L D x = true) (hD : 1 ≤ D) (hDLE : c0.cs.length ≤ D)
    (hlen : c0.cs.length = (decCfg L D x).cs.length + 1)
    (h0 : ∀ t, t < L + 1 → (g (oCs L D + t)).evalF (fun k => (vars x gs).getD k false)
      = decide (t < c0.cs.getD 0 0))
    (hsh : ∀ j, 1 ≤ j → j < D → c0.cs.getD j 0 = (decCfg L D x).cs.getD (j - 1) 0) :
    ∀ i, oCsN L D ≤ i → i < oRd L D →
      (csPushZone L D g i).evalF (fun k => (vars x gs).getD k false)
        = (encCfg L D c0).getD i false := by
  have hlenx : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  have hcsold : (decCfg L D x).cs.length ≤ D := (wf_decCfg hrow).2.1
  have hc1 : prefUnit (D + 1) (oCsN L D) x := (form_of_sat (rowOK_sat hrow)).2.2.1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  intro i hi1 hi2
  by_cases hA : i < oCs L D
  · -- campo de longitud: `|cs| ↦ |cs|+1`
    obtain ⟨u, rfl⟩ : ∃ u, i = oCsN L D + u := ⟨i - oCsN L D, by omega⟩
    have hu : u < D + 1 := by omega
    have hlt : oCsN L D + u < oCs L D := hA
    rw [csPushZone, ite_eq_left hlt]
    have hb : (shiftBit (oCsN L D) (oCsN L D + u)).bound < x.length := by
      have h := shiftBit_boundget (oCsN L D) (oCsN L D + u)
      omega
    rw [BVal.evalF_vars x gs _ hb,
      shiftBit_eval hc1 (Nat.le_add_right _ _) (by omega : oCsN L D + u < oCsN L D + (D + 1))]
    rw [Nat.add_sub_cancel_left, ← decCfg_cs_length hrow, ← hlen,
      encCfg_csN (c := c0) (i := u) hu]
  · -- celdas
    obtain ⟨q, rfl⟩ : ∃ q, i = oCs L D + q := ⟨i - oCs L D, by omega⟩
    have hq : q < D * (L + 1) := by omega
    obtain ⟨j, hjdef⟩ : ∃ j, j = q / (L + 1) := ⟨q / (L + 1), rfl⟩
    obtain ⟨t, htdef⟩ : ∃ t, t = q % (L + 1) := ⟨q % (L + 1), rfl⟩
    have hqjt : j * (L + 1) + t = q := by
      rw [hjdef, htdef, Nat.mul_comm (q / (L + 1)) (L + 1)]
      exact Nat.div_add_mod q (L + 1)
    have ht : t < L + 1 := by
      rw [htdef]; exact Nat.mod_lt q (by omega)
    have hjD : j < D := by
      rw [hjdef]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
    rw [← hqjt]
    by_cases hj0 : j = 0
    · -- celda 0
      rw [hj0, Nat.zero_mul, Nat.zero_add]
      rw [csPushZone, ite_eq_right (by omega : ¬ (oCs L D + t < oCs L D)),
        ite_eq_left (by omega : oCs L D + t < oCs L D + (L + 1)), h0 t ht]
      have hR : (encCfg L D c0).getD (oCs L D + t) false = decide (t < c0.cs.getD 0 0) := by
        have h := encCfg_stack (c := c0) hDLE (by omega : 0 < D) ht
        have e0 : oCs L D + (0 * (L + 1) + t) = oCs L D + t := by
          rw [Nat.zero_mul, Nat.zero_add]
        rw [e0] at h
        exact h
      rw [hR]
    · -- celdas j ≥ 1: copia el bit anterior
      have hj1 : 1 ≤ j := by omega
      have hJ : L + 1 ≤ j * (L + 1) := by
        have h := Nat.mul_le_mul_right (L + 1) hj1
        simpa using h
      rw [csPushZone, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        ite_eq_right (by omega : ¬ (oCs L D + (j * (L + 1) + t) < oCs L D + (L + 1)))]
      have hmul : (j - 1) * (L + 1) + (L + 1) = j * (L + 1) := by
        cases j with
        | zero => omega
        | succ j' =>
            show j' * (L + 1) + (L + 1) = (j' + 1) * (L + 1)
            rw [Nat.succ_mul]
      have hAB : j * (L + 1) + t = ((j - 1) * (L + 1) + t) + (L + 1) := by
        rw [Nat.add_assoc, Nat.add_comm t (L + 1), ← Nat.add_assoc, hmul]
      have hm : oCs L D + (j * (L + 1) + t) - (L + 1) = oCs L D + ((j - 1) * (L + 1) + t) := by
        rw [hAB, ← Nat.add_assoc, Nat.add_sub_cancel]
      rw [hm]
      show (vars x gs).getD (oCs L D + ((j - 1) * (L + 1) + t)) false = _
      have hlt1 : oCs L D + ((j - 1) * (L + 1) + t) < x.length := by omega
      rw [vars_stable x gs _ hlt1, rowGetD hrow _,
        encCfg_stack (c := decCfg L D x) hcsold (by omega : j - 1 < D) ht,
        encCfg_stack (c := c0) hDLE hjD ht, hsh j hj1 hjD]

/-! ## 4. La rama «salto a `e`» (`enter 0`, `enterB` con `k = 0`) -/

/-- Bloque de un salto a `e`: `pc := e` (constantes) y el resto copia la fila. -/
def asgJump (L _D e : Nat) (i : Nat) : BVal :=
  if i < L + 1 then BVal.cst (decide (i < e)) else BVal.bit i

theorem asgJump_bound {L D e : Nat} {i : Nat} (hi : i < cfgLen L D) :
    (asgJump L D e i).bound < cfgLen L D := by
  unfold asgJump
  by_cases h1 : i < L + 1
  · rw [ite_eq_left h1]
    exact zb_cst (cfgLen_pos L D) _
  · rw [ite_eq_right h1]
    exact zb_bit hi (Nat.le_refl _)

theorem asgJump_refls {L D e : Nat} {i k : Nat} (hi : i < cfgLen L D)
    (hk : k ∈ (asgJump L D e i).gate.refs) : k < cfgLen L D := by
  have h1 := BVal.refs_le hk
  have h2 := asgJump_bound (D := D) (e := e) hi
  omega

/-- **Rama «salto a `e`»**: si `c0` es `c` con el contador puesto a `e` (pila y estado
intactos), el bloque `asgJump` calcula `encCfg c0`. -/
theorem branch_jump (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) (e : Nat) (_he : e ≤ L) (c0 : Cfg)
    (hpc : c0.pc = e) (hcs : c0.cs = (decCfg L D x).cs) (hst : c0.st = (decCfg L D x).st) :
    GateSpec x (gs ++ asgGates (cfgLen L D) (asgJump L D e))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D) (asgJump L D e))).getD
            (x.length + gs.length + i) false
          = encBit L D c0 i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  obtain ⟨hspec, hval⟩ := asgGates_spec x gs hgs (cfgLen L D) (asgJump L D e) (by
    intro i hi k hk
    rw [hlen]
    exact asgJump_refls hi hk)
  refine ⟨hspec, fun i hi => ?_⟩
  rw [hval i hi]
  rw [← BVal.evalF_vars x gs _ (by rw [hlen]; exact asgJump_bound hi)]
  by_cases h1 : i < L + 1
  · rw [asgJump, ite_eq_left h1]
    show decide (i < e) = encBit L D c0 i
    rw [← encCfg_getD (c := c0) hi, encCfg_pc (c := c0) h1, hpc]
  · rw [asgJump, ite_eq_right h1, ← encCfg_getD (c := c0) hi]
    have hL1 : oCsN L D = L + 1 := rfl
    have hlo : oCsN L D ≤ i := by omega
    exact zone_id (c0 := c0) hrow hcs hst hi hlo

/-- **Rama `enter 0 e`**: salto a `e`. -/
theorem branch_enter0 (e : Nat) (x : Word) (gs : List Gate) (hgs : GateSpec x gs)
    (L D : Nat) (hrow : rowOK L D x = true) (he : e ≤ L) :
    GateSpec x (gs ++ asgGates (cfgLen L D) (asgJump L D e))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D) (asgJump L D e))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.enter 0 e) (decCfg L D x)) i :=
  branch_jump x gs hgs L D hrow e he _ rfl rfl rfl

/-! ## 5. La rama `enter k` con `k ≥ 1` -/

/-- Zona de la fila para `enter k` (`k ≥ 1`): contador `+1`, pila apilada con el unario de
`k`, resto identidad. -/
def asgEnterK (L D k : Nat) (i : Nat) : BVal :=
  if i < L + 1 then pcSuccBit i
  else if i < oRd L D then csPushZone L D (fun j => BVal.cst (decide (j - oCs L D < k))) i
  else BVal.bit i

theorem asgEnterK_bound {L D k : Nat} {i : Nat} (hi : i < cfgLen L D) :
    (asgEnterK L D k i).bound < cfgLen L D := by
  have hoff := offsets_lt L D
  unfold asgEnterK
  by_cases h1 : i < L + 1
  · rw [ite_eq_left h1]
    have h := pcSuccBit_boundget i
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : i < oRd L D
    · rw [ite_eq_left h2]
      exact csPushZone_bound h2 (Nat.le_refl _) (fun j _ _ => zb_cst (cfgLen_pos L D) _)
    · rw [ite_eq_right h2]
      exact zb_bit hi (Nat.le_refl _)

theorem asgEnterK_refs {L D k : Nat} {i kk : Nat} (hi : i < cfgLen L D)
    (hk : kk ∈ (asgEnterK L D k i).gate.refs) : kk < cfgLen L D := by
  have h1 := BVal.refs_le hk
  have h2 := asgEnterK_bound (k := k) hi
  omega

/-- **Rama `enter k` (`k ≥ 1`)**: el bloque `asgEnterK` calcula `encCfg (stepI (enter k e))`:
`pc ↦ pc+1`, `cs ↦ k :: cs` (y nada más). -/
theorem branch_enter (k : Nat) (hk : 1 ≤ k) (e : Nat) (x : Word) (gs : List Gate)
    (hgs : GateSpec x gs) (L D : Nat) (hrow : rowOK L D x = true)
    (_hkL : k ≤ L) (hroom : (decCfg L D x).cs.length < D) :
    GateSpec x (gs ++ asgGates (cfgLen L D) (asgEnterK L D k))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D) (asgEnterK L D k))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.enter k e) (decCfg L D x)) i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hoff := offsets_lt L D
  have hk0 : k ≠ 0 := by omega
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, k :: (decCfg L D x).cs, (decCfg L D x).st⟩
  have hstep : stepI (Instr.enter k e) (decCfg L D x) = c0 := by
    simp only [stepI, istepI, ite_eq_right hk0, packCfg]
    rfl
  have hcsle : c0.cs.length ≤ D := by
    show (k :: (decCfg L D x).cs).length ≤ D
    simp only [List.length_cons]; omega
  have hcslen : c0.cs.length = (decCfg L D x).cs.length + 1 := by
    show (k :: (decCfg L D x).cs).length = (decCfg L D x).cs.length + 1
    simp only [List.length_cons]
  obtain ⟨hspec, hval⟩ := asgGates_spec x gs hgs (cfgLen L D) (asgEnterK L D k) (by
    intro i hi kk hk'
    rw [hlen]
    exact asgEnterK_refs hi hk')
  refine ⟨hspec, fun i hi => ?_⟩
  rw [hval i hi, hstep]
  rw [← BVal.evalF_vars x gs _ (by rw [hlen]; exact asgEnterK_bound (k := k) hi)]
  by_cases h1 : i < L + 1
  · rw [asgEnterK, ite_eq_left h1]
    have hp1 : prefUnit (L + 1) (oPc L D) x := (form_of_sat (rowOK_sat hrow)).1
    have hb : (pcSuccBit i).bound < x.length := by
      have h := pcSuccBit_boundget i
      omega
    rw [BVal.evalF_vars x gs _ hb, pcSuccBit_eval hp1 h1,
      ← encCfg_getD (c := c0) hi, encCfg_pc (c := c0) h1]
  · rw [asgEnterK, ite_eq_right h1]
    have hL1 : oCsN L D = L + 1 := rfl
    by_cases h2 : i < oRd L D
    · rw [ite_eq_left h2, ← encCfg_getD (c := c0) hi]
      refine csPushZone_val hrow (by omega) hcsle hcslen ?_ ?_ i (by omega) h2
      · intro t ht
        have h0 : c0.cs.getD 0 0 = k := rfl
        rw [h0]
        show (BVal.cst (decide (oCs L D + t - oCs L D < k))).evalF
          (fun k => (vars x gs).getD k false) = decide (t < k)
        rw [show oCs L D + t - oCs L D = t from by omega]
        rfl
      · intro j hj1 hjD
        show c0.cs.getD j 0 = (decCfg L D x).cs.getD (j - 1) 0
        cases j with
        | zero => omega
        | succ j' => rfl
    · rw [ite_eq_right h2, ← encCfg_getD (c := c0) hi]
      exact zone_st (c0 := c0) hrow rfl hi (by omega)

/-! ## 6. No vacuidad: instancias sobre la fila de juguete -/

/-- En la fila de juguete (`L = 2`, `D = 1`) la pila decodificada es `[2]`. -/
theorem exCfg_cs : (decCfg 2 1 (encCfg 2 1 exCfg)).cs = [2] := by decide

/-- **Instancia de `branch_enter0`**: `enter 0 1` salta a `1`; como `pc` ya valía `1`, el
contador siguiente es `1` y su segundo bit unario (posición `1`) es `false`. -/
example : (vars (encCfg 2 1 exCfg)
      (([] : List Gate) ++ asgGates (cfgLen 2 1) (asgJump 2 1 1))).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + 1) false = false := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_enter0 1 (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 hrow
    (by decide)).2 1 (by decide : (1 : Nat) < cfgLen 2 1)
  rw [h, ← encCfg_getD (c := stepI (Instr.enter 0 1) (decCfg 2 1 (encCfg 2 1 exCfg)))
      (by decide : (1 : Nat) < cfgLen 2 1),
    encCfg_pc (c := stepI (Instr.enter 0 1) (decCfg 2 1 (encCfg 2 1 exCfg))) (i := 1)
      (by decide : (1 : Nat) < 2 + 1), decCfg_enc exCfg_wf]
  decide

/-- **Instancia de `branch_enter`**: con `D = 2` la pila `[2]` tiene sitio: apilar `1` deja
`|cs| = 2`, así que el bit 1 del campo de longitud (`oCsN + 1`) pasa a `true`. -/
example : (vars (encCfg 2 2 exCfg)
      (([] : List Gate) ++ asgGates (cfgLen 2 2) (asgEnterK 2 2 1))).getD
      ((encCfg 2 2 exCfg).length + ([] : List Gate).length + (oCsN 2 2 + 1)) false = true := by
  have hw : WF 2 2 exCfg := by
    refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
    intro k hk
    simp only [exCfg, List.mem_singleton] at hk
    omega
  have hrow : rowOK 2 2 (encCfg 2 2 exCfg) = true := rowOK_enc hw
  have h := (branch_enter 1 (by decide) 0 (encCfg 2 2 exCfg) [] (gateSpec_nil _) 2 2 hrow
    (by decide) (by decide)).2 (oCsN 2 2 + 1) (by decide : oCsN 2 2 + 1 < cfgLen 2 2)
  rw [h, ← encCfg_getD (c := stepI (Instr.enter 1 0) (decCfg 2 2 (encCfg 2 2 exCfg)))
      (by decide : oCsN 2 2 + 1 < cfgLen 2 2),
    encCfg_csN (c := stepI (Instr.enter 1 0) (decCfg 2 2 (encCfg 2 2 exCfg))) (i := 1)
      (by decide : (1 : Nat) < 2 + 1), decCfg_enc hw]
  decide


end Riveros.Cx
