import Riveros.Dispatch

/-!
# P14.4 (etapa 4b-4, trancha 1) — Asignación de bits: la fila siguiente como circuito

La etapa 4b-3 (`Dispatch.lean`) construyó el **despacho**: si la rama j (la que
corresponde a la instrucción que hay en el contador de programa) pone su bit de salida en
la variable f j, entonces `dispatchGates` devuelve la salida de la rama activa. Faltaba
**construir** las ramas. Este módulo da el marco con el que se construyen y cierra la
primera trancha: las ramas de instrucción doOp que sólo mueven el contador de programa
y los registros de un bit (out, flag, acc) o los cursores (read, wread).

## El marco: una puerta por bit de la fila siguiente

Un bit de la fila siguiente es siempre una función booleana **muy simple** de bits de la
fila actual: una constante, una copia, una negación, una conjunción o una disyunción de
dos bits (`BVal`). Con eso:

- `BVal.gate`, `BVal.eval`, **`BVal.eval_gate`**: cada `BVal` es una puerta y su valor
  sobre la fila es su función booleana; `BVal.bound` y `BVal.refs_le` acotan sus
  referencias;
- `asgGates n f`: n puertas, la i-ésima calcula el bit i de la fila siguiente
  (`asgGates_length`, `asgGates_succ`);
- **`asgGates_spec`**: si `GateSpec x gs` y todas las referencias son bits de la fila, el
  bloque conserva el invariante y su variable `x.length + gs.length + i` vale la
  evaluación del `BVal` i-ésimo.

## Las ramas

Para cada instrucción la asignación se escribe **por regiones** (los offsets de
`Config.lean`). La rama genérica doOp es contador +1 y todo lo demás idéntico salvo los
registros que toque la operación. `pcSuccBit` es el desplazamiento del unario
(bit i = [i-1 < pc]), que es lo que hace local la transición; `shiftBit` es la misma
construcción para un campo unario cualquiera (`shiftBit_eval`).

Los dos combinadores genéricos son **`branch_generic`** (cambia el contador y la zona de
banderas: `asgFlags` + `asgFlags_bound`) y **`branch_generic_counter`** (cambia el
contador y un campo de cursor: `asgCounter` + `asgCounter_bound`). Las pruebas de región
se apoyan en la estabilidad por campos: `encCfg_stable_cs`, `encCfg_stable_rd`,
`encCfg_stable_wrd`, `encCfg_stable_mid`, `encCfg_stable_tape`, `encCfg_flag_bit` y
`rowGetD`; `stepI` y `stepPure_eq_stepI` conectan el paso con `stepPure`. `decide_congr`
compara dos decisiones booleanas por equivalencia.

Cerradas en esta trancha (12 de las 33 ramas): outTrue, outFalse, flipOut, flagTrue,
flagFalse, accFalse, outAndFlag, andOutAcc, next, reset, witNext, resetW →
`branch_outTrue`, `branch_outFalse`, `branch_flipOut`, `branch_flagTrue`,
`branch_flagFalse`, `branch_accFalse`, `branch_outAndFlag`, `branch_andOutAcc`,
`branch_next`, `branch_reset`, `branch_witNext`, `branch_resetW`.

Cada una tiene la forma

    GateSpec x (gs ++ asgGates (cfgLen L D) (asg…))
    ∧ ∀ i < cfgLen L D, (variable del bit i) = encBit L D (stepI …) i

Tres ejemplos finales instancian `branch_outTrue`, `branch_flipOut` y `branch_reset`
sobre la fila de juguete (`exCfg`): no vacuidad.

Pendiente (tranchas siguientes): las ramas que leen un bit a posición variable
(`muxGates_val`), las que tocan las cintas (push, pop, clearAux, inputToAux, swapInAux,
clearWit, witPrependOut) y las de control (br, enter, enterB, loopStep), más el
constructor de CNF, la corrección global y el ensamblaje.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## 1. Valores de bit de la fila siguiente -/

/-- Función booleana de un bit de la fila: constante, copia, negación, conjunción o
disyunción de bits de la fila actual. -/
inductive BVal where
  | cst (b : Bool)
  | bit (i : Nat)
  | negB (i : Nat)
  | andB (i j : Nat)
  | orB (i j : Nat)
  deriving DecidableEq, Repr

/-- La puerta que calcula el `BVal` (la copia se hace con `conj a a`). -/
def BVal.gate : BVal → Gate
  | cst b => Gate.const b
  | bit i => Gate.conj i i
  | negB i => Gate.neg i
  | andB i j => Gate.conj i j
  | orB i j => Gate.disj i j

/-- Su valor sobre la fila `x`. -/
def BVal.eval (x : Word) : BVal → Bool
  | cst b => b
  | bit i => x.getD i false && x.getD i false
  | negB i => !x.getD i false
  | andB i j => x.getD i false && x.getD j false
  | orB i j => x.getD i false || x.getD j false

@[simp] theorem BVal.eval_cst (x : Word) (b : Bool) : (BVal.cst b).eval x = b := rfl

@[simp] theorem BVal.eval_bit (x : Word) (i : Nat) :
    (BVal.bit i).eval x = x.getD i false := Bool.and_self _

@[simp] theorem BVal.eval_negB (x : Word) (i : Nat) :
    (BVal.negB i).eval x = !x.getD i false := rfl

@[simp] theorem BVal.eval_andB (x : Word) (i j : Nat) :
    (BVal.andB i j).eval x = (x.getD i false && x.getD j false) := rfl

@[simp] theorem BVal.eval_orB (x : Word) (i j : Nat) :
    (BVal.orB i j).eval x = (x.getD i false || x.getD j false) := rfl

/-- La evaluación de la puerta sobre `x` es el valor booleano del `BVal`. -/
theorem BVal.eval_gate (x : Word) (b : BVal) :
    b.gate.eval (fun i => x.getD i false) = b.eval x := by
  cases b <;> simp [BVal.gate, Gate.eval]

/-- Cota de las referencias: las puertas de `b` sólo miran bits `≤ b.bound`. -/
def BVal.bound : BVal → Nat
  | cst _ => 0
  | bit i => i
  | negB i => i
  | andB i j => max i j
  | orB i j => max i j

theorem BVal.refs_le {b : BVal} {k : Nat} (hk : k ∈ b.gate.refs) : k ≤ b.bound := by
  cases b with
  | cst _ => simp [BVal.gate, Gate.refs] at hk
  | bit i => simp [BVal.gate, Gate.refs] at hk; show k ≤ i; omega
  | negB i => simp [BVal.gate, Gate.refs] at hk; show k ≤ i; omega
  | andB i j => simp [BVal.gate, Gate.refs] at hk; show k ≤ max i j; omega
  | orB i j => simp [BVal.gate, Gate.refs] at hk; show k ≤ max i j; omega

/-! ## 2. El bloque de asignación -/

/-- Bloque de `n` puertas: la puerta `i` calcula el bit `i` de la fila siguiente. -/
def asgGates (n : Nat) (f : Nat → BVal) : List Gate :=
  (List.range n).map (fun i => (f i).gate)

theorem asgGates_length (n : Nat) (f : Nat → BVal) : (asgGates n f).length = n := by
  simp [asgGates]

theorem asgGates_succ (n : Nat) (f : Nat → BVal) :
    asgGates (n + 1) f = asgGates n f ++ [(f n).gate] := by
  simp [asgGates, List.range_succ, List.map_append]

/-- **El bloque de asignación**: si las referencias de `f i` son bits de `x`, el bloque
conserva `GateSpec` y la variable `x.length + gs.length + i` vale `(f i).eval x`. -/
theorem asgGates_spec (x : Word) (gs : List Gate) (hgs : GateSpec x gs)
    (n : Nat) (f : Nat → BVal)
    (hfit : ∀ i, i < n → ∀ k, k ∈ (f i).gate.refs → k < x.length) :
    GateSpec x (gs ++ asgGates n f)
    ∧ ∀ i, (hi : i < n) →
        (vars x (gs ++ asgGates n f)).getD (x.length + gs.length + i) false = (f i).eval x := by
  induction n with
  | zero =>
      refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      simpa [asgGates] using hgs
  | succ n ih =>
      obtain ⟨hspec, hval⟩ := ih (fun i hi => hfit i (by omega))
      rw [asgGates_succ]
      have hassoc : gs ++ (asgGates n f ++ [(f n).gate])
          = (gs ++ asgGates n f) ++ [(f n).gate] := (List.append_assoc _ _ _).symm
      rw [hassoc]
      have hspec2 : GateSpec x ((gs ++ asgGates n f) ++ [(f n).gate]) := by
        refine ⟨gateOK_extend hspec.1 hspec.2 ?_, gateWFList_extend hspec.2 ?_⟩
        · intro k hk
          have h1 := hfit n (Nat.lt_succ_self n) k hk
          omega
        · intro k hk
          have h1 := hfit n (Nat.lt_succ_self n) k hk
          omega
      refine ⟨hspec2, ?_⟩
      intro i hi
      by_cases hlt : i < n
      · have hidx : x.length + gs.length + i < x.length + (gs ++ asgGates n f).length := by
          rw [List.length_append, asgGates_length]; omega
        rw [getD_vars_append_single x (gs ++ asgGates n f) (f n).gate hidx]
        exact hval i hlt
      · have he : n = i := by omega
        subst he
        have hnew := getD_vars_append_single_new x (gs ++ asgGates n f) (f n).gate
        rw [List.length_append, asgGates_length] at hnew
        rw [Nat.add_assoc, hnew, ← BVal.eval_gate (x := x) (b := f n)]
        apply Gate.eval_congr
        intro k hk
        exact vars_stable x (gs ++ asgGates n f) k (hfit n (Nat.lt_succ_self n) k hk)

/-! ## 3. Lectura de la fila por regiones -/

/-- Un bit de la fila es el bit de `encCfg (decCfg x)` (la decodificación es exacta). -/
theorem rowGetD {L D : Nat} {x : Word} (hrow : rowOK L D x = true) (i : Nat) :
    x.getD i false = (encCfg L D (decCfg L D x)).getD i false := by
  rw [encCfg_decCfg hrow]

/-- Zona `[oCsN, oFl)` (contadores y pila): coincide si `cs`, `read` y `wread` coinciden. -/
theorem encCfg_stable_mid {L D : Nat} {c c' : Cfg} (hcs : c.cs = c'.cs)
    (hrd : c.st.read = c'.st.read) (hwrd : c.st.wread = c'.st.wread)
    {i : Nat} (hlo : oCsN L D ≤ i) (hhi : i < oFl L D) :
    (encCfg L D c).getD i false = (encCfg L D c').getD i false := by
  have hi : i < cfgLen L D := by have := offsets_lt L D; omega
  rw [encCfg_getD hi, encCfg_getD hi]
  unfold encBit
  rw [ite_eq_right (by omega : ¬ i < oCsN L D), ite_eq_right (by omega : ¬ i < oCsN L D)]
  by_cases h2 : i < oCs L D
  · rw [ite_eq_left h2, ite_eq_left h2, hcs]
  · rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : i < oRd L D
    · rw [ite_eq_left h3, ite_eq_left h3, hcs]
    · rw [ite_eq_right h3, ite_eq_right h3]
      by_cases h4 : i < oWrd L D
      · rw [ite_eq_left h4, ite_eq_left h4, hrd]
      · rw [ite_eq_right h4, ite_eq_right h4, ite_eq_left hhi, ite_eq_left hhi, hwrd]

/-- Zona de la cinta `input`: `[oInp, oWit)`. -/
theorem encCfg_stable_inp {L D : Nat} {c c' : Cfg} (hinp : c.st.input = c'.st.input)
    {i : Nat} (hlo : oInp L D ≤ i) (hhi : i < oWit L D) :
    (encCfg L D c).getD i false = (encCfg L D c').getD i false := by
  have hi : i < cfgLen L D := by have := offsets_lt L D; omega
  have h0 : ¬ i < oCsN L D := by have := offsets_lt L D; omega
  have h1 : ¬ i < oCs L D := by have := offsets_lt L D; omega
  have h2 : ¬ i < oRd L D := by have := offsets_lt L D; omega
  have h3 : ¬ i < oWrd L D := by have := offsets_lt L D; omega
  have h4 : ¬ i < oFl L D := by have := offsets_lt L D; omega
  have h5 : ¬ i < oInp L D := by omega
  rw [encCfg_getD hi, encCfg_getD hi]
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    ite_eq_right h4, ite_eq_right h5, ite_eq_left hhi]
  rw [hinp]

/-- Zona de la cinta `wit`: `[oWit, oAux)`. -/
theorem encCfg_stable_wit {L D : Nat} {c c' : Cfg} (hwit : c.st.wit = c'.st.wit)
    {i : Nat} (hlo : oWit L D ≤ i) (hhi : i < oAux L D) :
    (encCfg L D c).getD i false = (encCfg L D c').getD i false := by
  have hi : i < cfgLen L D := by have := offsets_lt L D; omega
  have h0 : ¬ i < oCsN L D := by have := offsets_lt L D; omega
  have h1 : ¬ i < oCs L D := by have := offsets_lt L D; omega
  have h2 : ¬ i < oRd L D := by have := offsets_lt L D; omega
  have h3 : ¬ i < oWrd L D := by have := offsets_lt L D; omega
  have h4 : ¬ i < oFl L D := by have := offsets_lt L D; omega
  have h5 : ¬ i < oInp L D := by have := offsets_lt L D; omega
  have h6 : ¬ i < oWit L D := by omega
  rw [encCfg_getD hi, encCfg_getD hi]
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left hhi]
  rw [hwit]

/-- Zona de la cinta `aux`: `[oAux, cfgLen)`. -/
theorem encCfg_stable_aux {L D : Nat} {c c' : Cfg} (haux : c.st.aux = c'.st.aux)
    {i : Nat} (hlo : oAux L D ≤ i) (hhi : i < cfgLen L D) :
    (encCfg L D c).getD i false = (encCfg L D c').getD i false := by
  have h0 : ¬ i < oCsN L D := by have := offsets_lt L D; omega
  have h1 : ¬ i < oCs L D := by have := offsets_lt L D; omega
  have h2 : ¬ i < oRd L D := by have := offsets_lt L D; omega
  have h3 : ¬ i < oWrd L D := by have := offsets_lt L D; omega
  have h4 : ¬ i < oFl L D := by have := offsets_lt L D; omega
  have h5 : ¬ i < oInp L D := by have := offsets_lt L D; omega
  have h6 : ¬ i < oWit L D := by have := offsets_lt L D; omega
  have h7 : ¬ i < oAux L D := by omega
  rw [encCfg_getD hhi, encCfg_getD hhi]
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7,
    ite_eq_left hhi]
  rw [haux]

/-- Un bit de la zona de banderas `[oFl, oInp)`: es el `t`-ésimo de `[out, flag, acc]`. -/
theorem encCfg_flag_bit {L D : Nat} (c : Cfg) {i : Nat} (hlo : oFl L D ≤ i)
    (hhi : i < oInp L D) :
    (encCfg L D c).getD i false = [c.st.out, c.st.flag, c.st.acc].getD (i - oFl L D) false := by
  have ht : i - oFl L D < 3 := by have := oInp_eq L D; omega
  have h := encCfg_flags (L := L) (D := D) (c := c) (t := i - oFl L D) ht
  rw [show oFl L D + (i - oFl L D) = i from by omega] at h
  exact h

/-- Las tres cintas a la vez: la zona `[oInp, cfgLen)` coincide si las cintas coinciden. -/
theorem encCfg_stable_tape {L D : Nat} {c c' : Cfg} (hinp : c.st.input = c'.st.input)
    (hwit : c.st.wit = c'.st.wit) (haux : c.st.aux = c'.st.aux)
    {i : Nat} (hlo : oInp L D ≤ i) (hhi : i < cfgLen L D) :
    (encCfg L D c).getD i false = (encCfg L D c').getD i false := by
  by_cases h1 : i < oWit L D
  · exact encCfg_stable_inp hinp hlo h1
  · by_cases h2 : i < oAux L D
    · exact encCfg_stable_wit hwit (by omega) h2
    · exact encCfg_stable_aux haux (by omega) hhi

/-! ## 4. El desplazamiento `pc ↦ pc + 1` -/

/-- Unario de `pc + 1`: bit `0` constante `true` y el bit `i` copia el `i-1`. -/
def pcSuccBit (i : Nat) : BVal := if i = 0 then BVal.cst true else BVal.bit (i - 1)

theorem pcSuccBit_bound {i k : Nat} (hk : k ∈ (pcSuccBit i).gate.refs) : k ≤ i := by
  unfold pcSuccBit at hk
  by_cases h0 : i = 0
  · rw [ite_eq_left h0] at hk
    simp [BVal.gate, Gate.refs] at hk
  · rw [ite_eq_right h0] at hk
    simp [BVal.gate, Gate.refs] at hk
    omega

/-- **`pc + 1` en unario**: `[i < pc+1] = if i = 0 then true else [i-1 < pc]`. -/
theorem pcSuccBit_eval {L D : Nat} {x : Word} {i : Nat}
    (hpref : prefUnit (L + 1) (oPc L D) x) (hi : i < L + 1) :
    (pcSuccBit i).eval x = decide (i < (decCfg L D x).pc + 1) := by
  unfold pcSuccBit
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, h0]
    simp [BVal.eval, Nat.zero_lt_succ]
  · rw [ite_eq_right h0, BVal.eval_bit]
    have hb := bits_of_pref (L + 1) (oPc L D) x hpref (i - 1) (by omega)
    simp only [oPc, Nat.zero_add] at hb
    rw [hb]
    show decide (i - 1 < decUnaryAt (L + 1) (oPc L D) x)
      = decide (i < decUnaryAt (L + 1) (oPc L D) x + 1)
    by_cases hA : i - 1 < decUnaryAt (L + 1) (oPc L D) x
    · rw [decide_eq_true hA, decide_eq_true (by omega)]
    · rw [decide_eq_false hA, decide_eq_false (by omega)]

/-! ## 5. La configuración siguiente de una instrucción -/

/-- Configuración siguiente de una instrucción sobre `c` (el paso de `istep`, sin
absorción): lo que `stepPure` hace cuando `code c.pc = i`. -/
def stepI (i : Instr) (c : Cfg) : Cfg :=
  packCfg (istepI i c.pc c.cs c.st).1 (istepI i c.pc c.cs c.st).2.1

/-- `stepPure` es `stepI` con la instrucción que hay en `pc`. -/
theorem stepPure_eq_stepI {code : Nat → Instr} {c : Cfg} {i : Instr} (h : code c.pc = i) :
    stepPure code c = stepI i c := by
  simp only [stepPure, stepI, istep, h]
  rfl

/-! ## 6. Estabilidad por campos y el desplazamiento de un campo unario -/

/-- Igualdad de dos `decide` por equivalencia de las proposiciones. -/
theorem decide_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · have hq : q := h.mp hp
    rw [decide_eq_true hp, decide_eq_true hq]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    rw [decide_eq_false hp, decide_eq_false hq]

/-- Zona de la pila `[oCsN, oRd)`: coincide si `cs` coincide. -/
theorem encCfg_stable_cs {L D : Nat} {c c' : Cfg} (hcs : c.cs = c'.cs)
    {i : Nat} (hlo : oCsN L D ≤ i) (hhi : i < oRd L D) :
    (encCfg L D c).getD i false = (encCfg L D c').getD i false := by
  have hoff := offsets_lt L D
  have hi : i < cfgLen L D := by omega
  rw [encCfg_getD hi, encCfg_getD hi]
  unfold encBit
  rw [ite_eq_right (by omega : ¬ i < oCsN L D), ite_eq_right (by omega : ¬ i < oCsN L D)]
  by_cases h2 : i < oCs L D
  · rw [ite_eq_left h2, ite_eq_left h2, hcs]
  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left hhi, ite_eq_left hhi, hcs]

/-- Zona de `read` `[oRd, oWrd)`: coincide si `cs` y `read` coinciden. -/
theorem encCfg_stable_rd {L D : Nat} {c c' : Cfg}
    (hrd : c.st.read = c'.st.read) {i : Nat} (hlo : oRd L D ≤ i) (hhi : i < oWrd L D) :
    (encCfg L D c).getD i false = (encCfg L D c').getD i false := by
  have hoff := offsets_lt L D
  have hi : i < cfgLen L D := by omega
  rw [encCfg_getD hi, encCfg_getD hi]
  unfold encBit
  rw [ite_eq_right (by omega : ¬ i < oCsN L D), ite_eq_right (by omega : ¬ i < oCsN L D),
    ite_eq_right (by omega : ¬ i < oCs L D), ite_eq_right (by omega : ¬ i < oCs L D),
    ite_eq_right (by omega : ¬ i < oRd L D), ite_eq_right (by omega : ¬ i < oRd L D),
    ite_eq_left hhi, ite_eq_left hhi, hrd]

/-- Zona de `wread` `[oWrd, oFl)`: coincide si `cs` y `wread` coinciden. -/
theorem encCfg_stable_wrd {L D : Nat} {c c' : Cfg}
    (hwrd : c.st.wread = c'.st.wread) {i : Nat} (hlo : oWrd L D ≤ i) (hhi : i < oFl L D) :
    (encCfg L D c).getD i false = (encCfg L D c').getD i false := by
  have hoff := offsets_lt L D
  have hi : i < cfgLen L D := by omega
  rw [encCfg_getD hi, encCfg_getD hi]
  unfold encBit
  rw [ite_eq_right (by omega : ¬ i < oCsN L D), ite_eq_right (by omega : ¬ i < oCsN L D),
    ite_eq_right (by omega : ¬ i < oCs L D), ite_eq_right (by omega : ¬ i < oCs L D),
    ite_eq_right (by omega : ¬ i < oRd L D), ite_eq_right (by omega : ¬ i < oRd L D),
    ite_eq_right (by omega : ¬ i < oWrd L D), ite_eq_right (by omega : ¬ i < oWrd L D),
    ite_eq_left hhi, ite_eq_left hhi, hwrd]

/-- Unario de `k+1` en el campo que empieza en `off`: el primer bit del campo es `true` y
el bit `i` copia el bit `i-1` de la fila. -/
def shiftBit (off i : Nat) : BVal := if i = off then BVal.cst true else BVal.bit (i - 1)

theorem shiftBit_bound {off i k : Nat} (hk : k ∈ (shiftBit off i).gate.refs) : k ≤ i := by
  unfold shiftBit at hk
  by_cases h0 : i = off
  · rw [ite_eq_left h0] at hk
    simp [BVal.gate, Gate.refs] at hk
  · rw [ite_eq_right h0] at hk
    simp [BVal.gate, Gate.refs] at hk
    omega

/-- **`k + 1` en unario** en un campo `m`-ario que empieza en `off`. -/
theorem shiftBit_eval {m off : Nat} {x : Word} {i : Nat} (hpref : prefUnit m off x)
    (hlo : off ≤ i) (hi : i < off + m) :
    (shiftBit off i).eval x = decide (i - off < decUnaryAt m off x + 1) := by
  unfold shiftBit
  by_cases h0 : i = off
  · rw [ite_eq_left h0, h0, Nat.sub_self]
    simp only [BVal.eval_cst]
    exact (decide_eq_true (Nat.zero_lt_succ _)).symm
  · rw [ite_eq_right h0, BVal.eval_bit]
    have hk : i - off - 1 < m := by omega
    have hb := bits_of_pref m off x hpref (i - off - 1) hk
    have hidx : off + (i - off - 1) = i - 1 := by omega
    rw [hidx] at hb
    rw [hb]
    show decide (i - off - 1 < decUnaryAt m off x) = decide (i - off < decUnaryAt m off x + 1)
    exact decide_congr (by omega)

/-! ## 7. Marco genérico de una rama `doOp` -/

/-- Asignación de una rama `doOp` que mueve `pc` y toca **sólo** el campo de banderas:
`pc ↦ pc+1` (unario desplazado) y `f` en la zona de banderas. -/
def asgFlags (L D : Nat) (f : Nat → BVal) (i : Nat) : BVal :=
  if i < L + 1 then pcSuccBit i
  else if oFl L D ≤ i ∧ i < oInp L D then f i
  else BVal.bit i

/-- Asignación de una rama `doOp` que mueve `pc` y un contador de `L+1` bits (un solo
campo: `read` en `oRd`, `wread` en `oWrd`). -/
def asgCounter (L _D lo : Nat) (g : Nat → BVal) (i : Nat) : BVal :=
  if i < L + 1 then pcSuccBit i
  else if lo ≤ i ∧ i < lo + (L + 1) then g i
  else BVal.bit i

theorem asgFlags_pc {L D : Nat} (f : Nat → BVal) {i : Nat} (h : i < L + 1) :
    asgFlags L D f i = pcSuccBit i := by
  unfold asgFlags; rw [ite_eq_left h]

theorem asgFlags_fl {L D : Nat} (f : Nat → BVal) {i : Nat} (h1 : oFl L D ≤ i)
    (h2 : i < oInp L D) : asgFlags L D f i = f i := by
  have hoff := offsets_lt L D
  have hL1 : oCsN L D = L + 1 := rfl
  unfold asgFlags
  rw [ite_eq_right (by omega : ¬ i < L + 1), ite_eq_left ⟨h1, h2⟩]

theorem asgFlags_rest {L D : Nat} (f : Nat → BVal) {i : Nat} (h1 : ¬ i < L + 1)
    (h2 : ¬ (oFl L D ≤ i ∧ i < oInp L D)) : asgFlags L D f i = BVal.bit i := by
  unfold asgFlags; rw [ite_eq_right h1, ite_eq_right h2]

theorem asgCounter_pc {L D lo : Nat} (g : Nat → BVal) {i : Nat} (h : i < L + 1) :
    asgCounter L D lo g i = pcSuccBit i := by
  unfold asgCounter; rw [ite_eq_left h]

theorem asgCounter_zone {L D lo : Nat} (g : Nat → BVal) {i : Nat} (h1 : ¬ i < L + 1)
    (h : lo ≤ i) (h2 : i < lo + (L + 1)) : asgCounter L D lo g i = g i := by
  unfold asgCounter
  rw [ite_eq_right h1, ite_eq_left ⟨h, h2⟩]

theorem asgCounter_rest {L D lo : Nat} (g : Nat → BVal) {i : Nat} (h1 : ¬ i < L + 1)
    (h2 : ¬ (lo ≤ i ∧ i < lo + (L + 1))) : asgCounter L D lo g i = BVal.bit i := by
  unfold asgCounter; rw [ite_eq_right h1, ite_eq_right h2]

theorem asgFlags_bound {L D : Nat} (f : Nat → BVal)
    (hf : ∀ i, oFl L D ≤ i → i < oInp L D → (f i).bound < cfgLen L D)
    {i k : Nat} (hi : i < cfgLen L D) (hk : k ∈ (asgFlags L D f i).gate.refs) :
    k < cfgLen L D := by
  by_cases h1 : i < L + 1
  · rw [asgFlags_pc f h1] at hk
    have := pcSuccBit_bound hk
    omega
  · by_cases h2 : oFl L D ≤ i ∧ i < oInp L D
    · rw [asgFlags_fl f h2.1 h2.2] at hk
      have h1 := BVal.refs_le hk
      have h2 := hf i h2.1 h2.2
      omega
    · rw [asgFlags_rest f h1 h2] at hk
      simp [BVal.gate, Gate.refs] at hk
      omega

theorem asgCounter_bound {L D lo : Nat} (g : Nat → BVal)
    (hg : ∀ i, lo ≤ i → i < lo + (L + 1) → (g i).bound < cfgLen L D)
    {i k : Nat} (hi : i < cfgLen L D) (hk : k ∈ (asgCounter L D lo g i).gate.refs) :
    k < cfgLen L D := by
  by_cases h1 : i < L + 1
  · rw [asgCounter_pc g h1] at hk
    have := pcSuccBit_bound hk
    omega
  · by_cases h2 : lo ≤ i ∧ i < lo + (L + 1)
    · rw [asgCounter_zone g h1 h2.1 h2.2] at hk
      have h1 := BVal.refs_le hk
      have h2 := hg i h2.1 h2.2
      omega
    · rw [asgCounter_rest g h1 h2] at hk
      simp [BVal.gate, Gate.refs] at hk
      omega

/-- **Rama genérica (banderas)**: `pc ↦ pc+1`; en la zona de banderas `f i`; y en las demás
zonas (pila, cursores, cintas) la identidad. Si `c0` es la configuración siguiente, el
bloque calcula sus bits. -/
theorem branch_generic (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) (c0 : Cfg) (f : Nat → BVal)
    (hfits : ∀ i, oFl L D ≤ i → i < oInp L D → (f i).bound < cfgLen L D)
    (hpc : c0.pc = (decCfg L D x).pc + 1)
    (hmid : c0.cs = (decCfg L D x).cs ∧ c0.st.read = (decCfg L D x).st.read
      ∧ c0.st.wread = (decCfg L D x).st.wread)
    (htape : c0.st.input = (decCfg L D x).st.input ∧ c0.st.wit = (decCfg L D x).st.wit
      ∧ c0.st.aux = (decCfg L D x).st.aux)
    (hfl : ∀ i, oFl L D ≤ i → i < oInp L D →
      (f i).eval x = (encCfg L D c0).getD i false) :
    GateSpec x (gs ++ asgGates (cfgLen L D) (asgFlags L D f))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D) (asgFlags L D f))).getD
            (x.length + gs.length + i) false
          = encBit L D c0 i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  obtain ⟨hp1, hp2, hc1, hc2, hcells, hr1, hr2, hw1, hw2, hi1, hi2, hipad, ht1, ht2, htpad,
    ha1, ha2, hapad, htc⟩ := form_of_sat (rowOK_sat hrow)
  obtain ⟨hspec, hval⟩ := asgGates_spec x gs hgs (cfgLen L D) (asgFlags L D f) (by
    intro i hi k hk
    rw [hlen]
    exact asgFlags_bound f hfits hi hk)
  refine ⟨hspec, fun i hi => ?_⟩
  rw [hval i hi, ← encCfg_getD (c := c0) hi]
  by_cases h1 : i < L + 1
  · rw [asgFlags_pc f h1, pcSuccBit_eval hp1 h1, encCfg_pc (c := c0) h1, hpc]
  · by_cases h2 : oInp L D ≤ i
    · rw [asgFlags_rest f h1 (by omega), BVal.eval_bit, rowGetD hrow i]
      exact encCfg_stable_tape (i := i) htape.1.symm htape.2.1.symm htape.2.2.symm h2 hi
    · by_cases h3 : oFl L D ≤ i
      · have hhi : i < oInp L D := by omega
        rw [asgFlags_fl f h3 hhi]
        exact hfl i h3 hhi
      · have hlo' : oCsN L D ≤ i := by simp only [oCsN]; omega
        have hhi' : i < oFl L D := by omega
        rw [asgFlags_rest f h1 (by omega), BVal.eval_bit, rowGetD hrow i]
        exact encCfg_stable_mid (i := i) hmid.1.symm hmid.2.1.symm hmid.2.2.symm hlo' hhi'

/-- **Rama genérica (contador)**: `pc ↦ pc+1`; en la zona `[lo, lo+(L+1))` el contador se
actualiza con `g`; resto identidad. -/
theorem branch_generic_counter (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) (c0 : Cfg) (lo : Nat) (g : Nat → BVal)
    (hgits : ∀ i, lo ≤ i → i < lo + (L + 1) → (g i).bound < cfgLen L D)
    (hpc : c0.pc = (decCfg L D x).pc + 1)
    (hzone : ∀ i, lo ≤ i → i < lo + (L + 1) → (encCfg L D c0).getD i false = (g i).eval x)
    (hmid : ∀ i, oCsN L D ≤ i → i < oFl L D → ¬ (lo ≤ i ∧ i < lo + (L + 1)) →
      (encCfg L D c0).getD i false = (encCfg L D (decCfg L D x)).getD i false)
    (hfl : c0.st.out = (decCfg L D x).st.out ∧ c0.st.flag = (decCfg L D x).st.flag
      ∧ c0.st.acc = (decCfg L D x).st.acc)
    (htape : c0.st.input = (decCfg L D x).st.input ∧ c0.st.wit = (decCfg L D x).st.wit
      ∧ c0.st.aux = (decCfg L D x).st.aux) :
    GateSpec x (gs ++ asgGates (cfgLen L D) (asgCounter L D lo g))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D) (asgCounter L D lo g))).getD
            (x.length + gs.length + i) false
          = encBit L D c0 i := by
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hInp : oInp L D = oFl L D + 3 := rfl
  obtain ⟨hp1, hp2, hc1, hc2, hcells, hr1, hr2, hw1, hw2, hi1, hi2, hipad, ht1, ht2, htpad,
    ha1, ha2, hapad, htc⟩ := form_of_sat (rowOK_sat hrow)
  obtain ⟨hspec, hval⟩ := asgGates_spec x gs hgs (cfgLen L D) (asgCounter L D lo g) (by
    intro i hi k hk
    rw [hlen]
    exact asgCounter_bound g hgits hi hk)
  refine ⟨hspec, fun i hi => ?_⟩
  rw [hval i hi, ← encCfg_getD (c := c0) hi]
  by_cases h1 : i < L + 1
  · rw [asgCounter_pc g h1, pcSuccBit_eval hp1 h1, encCfg_pc (c := c0) h1, hpc]
  · by_cases h2 : lo ≤ i ∧ i < lo + (L + 1)
    · rw [asgCounter_zone g h1 h2.1 h2.2]
      exact (hzone i h2.1 h2.2).symm
    · by_cases h3 : oInp L D ≤ i
      · rw [asgCounter_rest g h1 h2, BVal.eval_bit, rowGetD hrow i]
        exact encCfg_stable_tape (i := i) htape.1.symm htape.2.1.symm htape.2.2.symm h3 hi
      · by_cases h4 : oFl L D ≤ i
        · have hhi : i < oInp L D := by omega
          rw [asgCounter_rest g h1 h2, BVal.eval_bit, rowGetD hrow i,
            encCfg_flag_bit (c := decCfg L D x) h4 hhi, encCfg_flag_bit (c := c0) h4 hhi]
          have hq : i - oFl L D = 0 ∨ i - oFl L D = 1 ∨ i - oFl L D = 2 := by omega
          rcases hq with hq | hq | hq
          · rw [hq]; exact hfl.1.symm
          · rw [hq]; exact hfl.2.1.symm
          · rw [hq]; exact hfl.2.2.symm
        · have hlo' : oCsN L D ≤ i := by simp only [oCsN]; omega
          have hhi' : i < oFl L D := by omega
          rw [asgCounter_rest g h1 h2, BVal.eval_bit, rowGetD hrow i]
          exact (hmid i hlo' hhi' h2).symm

/-! ## 8. Las doce ramas de registro -/

/-- **Rama `doOp outTrue`** (`out := true`). -/
theorem branch_outTrue (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D then BVal.cst true else BVal.bit i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgFlags L D (fun i => if i = oFl L D then BVal.cst true else BVal.bit i)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.outTrue) (decCfg L D x)) i := by
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs, { (decCfg L D x).st with out := true }⟩
  have hstep : stepI (Instr.doOp Op.outTrue) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic x gs hgs L D hrow c0 _ ?_ rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_
  · intro i h1 h2
    have hoff := offsets_lt L D
    by_cases hq : i = oFl L D
    · rw [ite_eq_left hq]
      simp only [BVal.bound]
      omega
    · rw [ite_eq_right hq]
      simp only [BVal.bound]
      omega
  · intro i h1 h2
    by_cases hq : i = oFl L D
    · rw [ite_eq_left hq, hq]
      simp only [BVal.eval_cst]
      rw [encCfg_out (c := c0)]
    · rw [ite_eq_right hq, BVal.eval_bit]
      have hoff := offsets_lt L D
      have hInp : oInp L D = oFl L D + 3 := rfl
      rw [rowGetD hrow i, encCfg_flag_bit (c := decCfg L D x) h1 h2,
        encCfg_flag_bit (c := c0) h1 h2]
      rcases (by omega : i - oFl L D = 1 ∨ i - oFl L D = 2) with h | h <;> rw [h] <;> rfl

/-- **Rama `doOp outFalse`** (`out := false`). -/
theorem branch_outFalse (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D then BVal.cst false else BVal.bit i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgFlags L D (fun i => if i = oFl L D then BVal.cst false else BVal.bit i)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.outFalse) (decCfg L D x)) i := by
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs, { (decCfg L D x).st with out := false }⟩
  have hstep : stepI (Instr.doOp Op.outFalse) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic x gs hgs L D hrow c0 _ ?_ rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_
  · intro i h1 h2
    have hoff := offsets_lt L D
    by_cases hq : i = oFl L D
    · rw [ite_eq_left hq]
      simp only [BVal.bound]
      omega
    · rw [ite_eq_right hq]
      simp only [BVal.bound]
      omega
  · intro i h1 h2
    by_cases hq : i = oFl L D
    · rw [ite_eq_left hq, hq]
      simp only [BVal.eval_cst]
      rw [encCfg_out (c := c0)]
    · rw [ite_eq_right hq, BVal.eval_bit]
      have hoff := offsets_lt L D
      have hInp : oInp L D = oFl L D + 3 := rfl
      rw [rowGetD hrow i, encCfg_flag_bit (c := decCfg L D x) h1 h2,
        encCfg_flag_bit (c := c0) h1 h2]
      rcases (by omega : i - oFl L D = 1 ∨ i - oFl L D = 2) with h | h <;> rw [h] <;> rfl

/-- **Rama `doOp flipOut`** (`out := !out`). -/
theorem branch_flipOut (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D then BVal.negB (oFl L D) else BVal.bit i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgFlags L D
              (fun i => if i = oFl L D then BVal.negB (oFl L D) else BVal.bit i)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.flipOut) (decCfg L D x)) i := by
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs,
    { (decCfg L D x).st with out := !(decCfg L D x).st.out }⟩
  have hstep : stepI (Instr.doOp Op.flipOut) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic x gs hgs L D hrow c0 _ ?_ rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_
  · intro i h1 h2
    have hoff := offsets_lt L D
    by_cases hq : i = oFl L D
    · rw [ite_eq_left hq]
      simp only [BVal.bound]
      omega
    · rw [ite_eq_right hq]
      simp only [BVal.bound]
      omega
  · intro i h1 h2
    by_cases hq : i = oFl L D
    · rw [ite_eq_left hq, hq]
      simp only [BVal.eval_negB]
      rw [rowGetD hrow (oFl L D), encCfg_out (c := decCfg L D x), encCfg_out (c := c0)]
    · rw [ite_eq_right hq, BVal.eval_bit]
      have hoff := offsets_lt L D
      have hInp : oInp L D = oFl L D + 3 := rfl
      rw [rowGetD hrow i, encCfg_flag_bit (c := decCfg L D x) h1 h2,
        encCfg_flag_bit (c := c0) h1 h2]
      rcases (by omega : i - oFl L D = 1 ∨ i - oFl L D = 2) with h | h <;> rw [h] <;> rfl

/-- **Rama `doOp flagTrue`** (`flag := true`). -/
theorem branch_flagTrue (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D + 1 then BVal.cst true else BVal.bit i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgFlags L D
              (fun i => if i = oFl L D + 1 then BVal.cst true else BVal.bit i)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.flagTrue) (decCfg L D x)) i := by
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs, { (decCfg L D x).st with flag := true }⟩
  have hstep : stepI (Instr.doOp Op.flagTrue) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic x gs hgs L D hrow c0 _ ?_ rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_
  · intro i h1 h2
    have hoff := offsets_lt L D
    by_cases hq : i = oFl L D + 1
    · rw [ite_eq_left hq]
      simp only [BVal.bound]
      omega
    · rw [ite_eq_right hq]
      simp only [BVal.bound]
      omega
  · intro i h1 h2
    by_cases hq : i = oFl L D + 1
    · rw [ite_eq_left hq, hq]
      simp only [BVal.eval_cst]
      rw [encCfg_flag (c := c0)]
    · rw [ite_eq_right hq, BVal.eval_bit]
      have hoff := offsets_lt L D
      have hInp : oInp L D = oFl L D + 3 := rfl
      rw [rowGetD hrow i, encCfg_flag_bit (c := decCfg L D x) h1 h2,
        encCfg_flag_bit (c := c0) h1 h2]
      rcases (by omega : i - oFl L D = 0 ∨ i - oFl L D = 2) with h | h <;> rw [h] <;> rfl

/-- **Rama `doOp flagFalse`** (`flag := false`). -/
theorem branch_flagFalse (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D + 1 then BVal.cst false else BVal.bit i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgFlags L D
              (fun i => if i = oFl L D + 1 then BVal.cst false else BVal.bit i)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.flagFalse) (decCfg L D x)) i := by
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs, { (decCfg L D x).st with flag := false }⟩
  have hstep : stepI (Instr.doOp Op.flagFalse) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic x gs hgs L D hrow c0 _ ?_ rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_
  · intro i h1 h2
    have hoff := offsets_lt L D
    by_cases hq : i = oFl L D + 1
    · rw [ite_eq_left hq]
      simp only [BVal.bound]
      omega
    · rw [ite_eq_right hq]
      simp only [BVal.bound]
      omega
  · intro i h1 h2
    by_cases hq : i = oFl L D + 1
    · rw [ite_eq_left hq, hq]
      simp only [BVal.eval_cst]
      rw [encCfg_flag (c := c0)]
    · rw [ite_eq_right hq, BVal.eval_bit]
      have hoff := offsets_lt L D
      have hInp : oInp L D = oFl L D + 3 := rfl
      rw [rowGetD hrow i, encCfg_flag_bit (c := decCfg L D x) h1 h2,
        encCfg_flag_bit (c := c0) h1 h2]
      rcases (by omega : i - oFl L D = 0 ∨ i - oFl L D = 2) with h | h <;> rw [h] <;> rfl

/-- **Rama `doOp accFalse`** (`acc := false`). -/
theorem branch_accFalse (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D + 2 then BVal.cst false else BVal.bit i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgFlags L D
              (fun i => if i = oFl L D + 2 then BVal.cst false else BVal.bit i)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.accFalse) (decCfg L D x)) i := by
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs, { (decCfg L D x).st with acc := false }⟩
  have hstep : stepI (Instr.doOp Op.accFalse) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic x gs hgs L D hrow c0 _ ?_ rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_
  · intro i h1 h2
    have hoff := offsets_lt L D
    by_cases hq : i = oFl L D + 2
    · rw [ite_eq_left hq]
      simp only [BVal.bound]
      omega
    · rw [ite_eq_right hq]
      simp only [BVal.bound]
      omega
  · intro i h1 h2
    by_cases hq : i = oFl L D + 2
    · rw [ite_eq_left hq, hq]
      simp only [BVal.eval_cst]
      rw [encCfg_acc (c := c0)]
    · rw [ite_eq_right hq, BVal.eval_bit]
      have hoff := offsets_lt L D
      have hInp : oInp L D = oFl L D + 3 := rfl
      rw [rowGetD hrow i, encCfg_flag_bit (c := decCfg L D x) h1 h2,
        encCfg_flag_bit (c := c0) h1 h2]
      rcases (by omega : i - oFl L D = 0 ∨ i - oFl L D = 1) with h | h <;> rw [h] <;> rfl

/-- **Rama `doOp outAndFlag`** (`out := out && flag`). -/
theorem branch_outAndFlag (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D then BVal.andB (oFl L D) (oFl L D + 1)
          else BVal.bit i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgFlags L D (fun i => if i = oFl L D then BVal.andB (oFl L D) (oFl L D + 1)
              else BVal.bit i)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.outAndFlag) (decCfg L D x)) i := by
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs,
    { (decCfg L D x).st with out := ((decCfg L D x).st.out && (decCfg L D x).st.flag) }⟩
  have hstep : stepI (Instr.doOp Op.outAndFlag) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic x gs hgs L D hrow c0 _ ?_ rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_
  · intro i h1 h2
    have hoff := offsets_lt L D
    by_cases hq : i = oFl L D
    · rw [ite_eq_left hq]
      have hb : (BVal.andB (oFl L D) (oFl L D + 1)).bound = oFl L D + 1 :=
        Nat.max_eq_right (by omega)
      rw [hb]
      omega
    · rw [ite_eq_right hq]
      simp only [BVal.bound]
      omega
  · intro i h1 h2
    by_cases hq : i = oFl L D
    · rw [ite_eq_left hq, hq]
      simp only [BVal.eval_andB]
      rw [rowGetD hrow (oFl L D), rowGetD hrow (oFl L D + 1), encCfg_out (c := decCfg L D x),
        encCfg_flag (c := decCfg L D x), encCfg_out (c := c0)]
    · rw [ite_eq_right hq, BVal.eval_bit]
      have hoff := offsets_lt L D
      have hInp : oInp L D = oFl L D + 3 := rfl
      rw [rowGetD hrow i, encCfg_flag_bit (c := decCfg L D x) h1 h2,
        encCfg_flag_bit (c := c0) h1 h2]
      rcases (by omega : i - oFl L D = 1 ∨ i - oFl L D = 2) with h | h <;> rw [h] <;> rfl

/-- **Rama `doOp andOutAcc`** (`out := out && acc`). -/
theorem branch_andOutAcc (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D then BVal.andB (oFl L D) (oFl L D + 2)
          else BVal.bit i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgFlags L D (fun i => if i = oFl L D then BVal.andB (oFl L D) (oFl L D + 2)
              else BVal.bit i)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.andOutAcc) (decCfg L D x)) i := by
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs,
    { (decCfg L D x).st with out := ((decCfg L D x).st.out && (decCfg L D x).st.acc) }⟩
  have hstep : stepI (Instr.doOp Op.andOutAcc) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic x gs hgs L D hrow c0 _ ?_ rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_
  · intro i h1 h2
    have hoff := offsets_lt L D
    by_cases hq : i = oFl L D
    · rw [ite_eq_left hq]
      have hb : (BVal.andB (oFl L D) (oFl L D + 2)).bound = oFl L D + 2 :=
        Nat.max_eq_right (by omega)
      rw [hb]
      omega
    · rw [ite_eq_right hq]
      simp only [BVal.bound]
      omega
  · intro i h1 h2
    by_cases hq : i = oFl L D
    · rw [ite_eq_left hq, hq]
      simp only [BVal.eval_andB]
      rw [rowGetD hrow (oFl L D), rowGetD hrow (oFl L D + 2), encCfg_out (c := decCfg L D x),
        encCfg_acc (c := decCfg L D x), encCfg_out (c := c0)]
    · rw [ite_eq_right hq, BVal.eval_bit]
      have hoff := offsets_lt L D
      have hInp : oInp L D = oFl L D + 3 := rfl
      rw [rowGetD hrow i, encCfg_flag_bit (c := decCfg L D x) h1 h2,
        encCfg_flag_bit (c := c0) h1 h2]
      rcases (by omega : i - oFl L D = 1 ∨ i - oFl L D = 2) with h | h <;> rw [h] <;> rfl

/-- **Rama `doOp next`** (`read := read + 1`). -/
theorem branch_next (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgCounter L D (oRd L D) (fun i => shiftBit (oRd L D) i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgCounter L D (oRd L D) (fun i => shiftBit (oRd L D) i)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.next) (decCfg L D x)) i := by
  obtain ⟨_, _, _, _, _, hr1, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    form_of_sat (rowOK_sat hrow)
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs,
    { (decCfg L D x).st with read := (decCfg L D x).st.read + 1 }⟩
  have hstep : stepI (Instr.doOp Op.next) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic_counter x gs hgs L D hrow c0 (oRd L D) _ ?_ rfl ?_ ?_ ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩
  · intro i hlo hhi
    have hoff := offsets_lt L D
    have hW : oWrd L D = oRd L D + (L + 1) := rfl
    unfold shiftBit
    by_cases hq : i = oRd L D
    · rw [ite_eq_left hq]
      simp only [BVal.bound]
      omega
    · rw [ite_eq_right hq]
      simp only [BVal.bound]
      omega
  · intro i hlo hhi
    have hoff := offsets_lt L D
    have hW : oWrd L D = oRd L D + (L + 1) := rfl
    have hlt : i - oRd L D < L + 1 := by omega
    have hie : i = oRd L D + (i - oRd L D) := by omega
    rw [hie, encCfg_rd (c := c0) hlt]
    rw [show c0.st.read = decUnaryAt (L + 1) (oRd L D) x + 1 from rfl]
    have h1 := shiftBit_eval (m := L + 1) (off := oRd L D) (i := oRd L D + (i - oRd L D))
      hr1 (by omega) (by omega)
    rw [h1]
    exact decide_congr (by omega)
  · intro i hlo hhi h2
    have hoff := offsets_lt L D
    have hW : oWrd L D = oRd L D + (L + 1) := rfl
    by_cases hlt : i < oRd L D
    · have hlo' : oCsN L D ≤ i := by omega
      exact encCfg_stable_cs (i := i) (c := c0) (c' := decCfg L D x) rfl hlo' hlt
    · have hge : oRd L D ≤ i := by omega
      have hnot : ¬ (i < oRd L D + (L + 1)) := fun hc => h2 ⟨hge, hc⟩
      have hlo' : oWrd L D ≤ i := by rw [hW]; omega
      exact encCfg_stable_wrd (i := i) (c := c0) (c' := decCfg L D x) rfl hlo' hhi

/-- **Rama `doOp reset`** (`read := 0`). -/
theorem branch_reset (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgCounter L D (oRd L D) (fun _ => BVal.cst false)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgCounter L D (oRd L D) (fun _ => BVal.cst false)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.reset) (decCfg L D x)) i := by
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs,
    { (decCfg L D x).st with read := 0 }⟩
  have hstep : stepI (Instr.doOp Op.reset) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic_counter x gs hgs L D hrow c0 (oRd L D) _ ?_ rfl ?_ ?_ ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩
  · intro i hlo hhi
    simp only [BVal.bound]
    have hoff := offsets_lt L D
    omega
  · intro i hlo hhi
    have hoff := offsets_lt L D
    have hW : oWrd L D = oRd L D + (L + 1) := rfl
    have hlt : i - oRd L D < L + 1 := by omega
    have hie : i = oRd L D + (i - oRd L D) := by omega
    rw [hie, encCfg_rd (c := c0) hlt]
    simp only [BVal.eval_cst]
    rw [decide_eq_false (by omega : ¬ (i - oRd L D < 0))]
  · intro i hlo hhi h2
    have hoff := offsets_lt L D
    have hW : oWrd L D = oRd L D + (L + 1) := rfl
    by_cases hlt : i < oRd L D
    · have hlo' : oCsN L D ≤ i := by omega
      exact encCfg_stable_cs (i := i) (c := c0) (c' := decCfg L D x) rfl hlo' hlt
    · have hge : oRd L D ≤ i := by omega
      have hnot : ¬ (i < oRd L D + (L + 1)) := fun hc => h2 ⟨hge, hc⟩
      have hlo' : oWrd L D ≤ i := by rw [hW]; omega
      exact encCfg_stable_wrd (i := i) (c := c0) (c' := decCfg L D x) rfl hlo' hhi

/-- **Rama `doOp witNext`** (`wread := wread + 1`). -/
theorem branch_witNext (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgCounter L D (oWrd L D) (fun i => shiftBit (oWrd L D) i)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgCounter L D (oWrd L D) (fun i => shiftBit (oWrd L D) i)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.witNext) (decCfg L D x)) i := by
  obtain ⟨_, _, _, _, _, _, _, hw1, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    form_of_sat (rowOK_sat hrow)
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs,
    { (decCfg L D x).st with wread := (decCfg L D x).st.wread + 1 }⟩
  have hstep : stepI (Instr.doOp Op.witNext) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic_counter x gs hgs L D hrow c0 (oWrd L D) _ ?_ rfl ?_ ?_ ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩
  · intro i hlo hhi
    have hoff := offsets_lt L D
    have hF : oFl L D = oWrd L D + (L + 1) := rfl
    unfold shiftBit
    by_cases hq : i = oWrd L D
    · rw [ite_eq_left hq]
      simp only [BVal.bound]
      omega
    · rw [ite_eq_right hq]
      simp only [BVal.bound]
      omega
  · intro i hlo hhi
    have hoff := offsets_lt L D
    have hF : oFl L D = oWrd L D + (L + 1) := rfl
    have hlt : i - oWrd L D < L + 1 := by omega
    have hie : i = oWrd L D + (i - oWrd L D) := by omega
    rw [hie, encCfg_wrd (c := c0) hlt]
    rw [show c0.st.wread = decUnaryAt (L + 1) (oWrd L D) x + 1 from rfl]
    have h1 := shiftBit_eval (m := L + 1) (off := oWrd L D) (i := oWrd L D + (i - oWrd L D))
      hw1 (by omega) (by omega)
    rw [h1]
    exact decide_congr (by omega)
  · intro i hlo hhi h2
    have hoff := offsets_lt L D
    have hF : oFl L D = oWrd L D + (L + 1) := rfl
    by_cases hlt : i < oRd L D
    · have hlo' : oCsN L D ≤ i := by omega
      exact encCfg_stable_cs (i := i) (c := c0) (c' := decCfg L D x) rfl hlo' hlt
    · have hge : oRd L D ≤ i := by omega
      have hnw : ¬ (oWrd L D ≤ i) := by
        intro hle
        have hlt2 : i < oWrd L D + (L + 1) := by rw [← hF]; exact hhi
        exact h2 ⟨hle, hlt2⟩
      have hhi' : i < oWrd L D := by omega
      exact encCfg_stable_rd (i := i) (c := c0) (c' := decCfg L D x) rfl hge hhi'

/-- **Rama `doOp resetW`** (`wread := 0`). -/
theorem branch_resetW (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) :
    GateSpec x (gs ++ asgGates (cfgLen L D)
        (asgCounter L D (oWrd L D) (fun _ => BVal.cst false)))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ asgGates (cfgLen L D)
            (asgCounter L D (oWrd L D) (fun _ => BVal.cst false)))).getD
            (x.length + gs.length + i) false
          = encBit L D (stepI (Instr.doOp Op.resetW) (decCfg L D x)) i := by
  let c0 : Cfg := ⟨(decCfg L D x).pc + 1, (decCfg L D x).cs,
    { (decCfg L D x).st with wread := 0 }⟩
  have hstep : stepI (Instr.doOp Op.resetW) (decCfg L D x) = c0 := rfl
  rw [hstep]
  refine branch_generic_counter x gs hgs L D hrow c0 (oWrd L D) _ ?_ rfl ?_ ?_ ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩
  · intro i hlo hhi
    simp only [BVal.bound]
    have hoff := offsets_lt L D
    omega
  · intro i hlo hhi
    have hoff := offsets_lt L D
    have hF : oFl L D = oWrd L D + (L + 1) := rfl
    have hlt : i - oWrd L D < L + 1 := by omega
    have hie : i = oWrd L D + (i - oWrd L D) := by omega
    rw [hie, encCfg_wrd (c := c0) hlt]
    simp only [BVal.eval_cst]
    rw [decide_eq_false (by omega : ¬ (i - oWrd L D < 0))]
  · intro i hlo hhi h2
    have hoff := offsets_lt L D
    have hF : oFl L D = oWrd L D + (L + 1) := rfl
    by_cases hlt : i < oRd L D
    · have hlo' : oCsN L D ≤ i := by omega
      exact encCfg_stable_cs (i := i) (c := c0) (c' := decCfg L D x) rfl hlo' hlt
    · have hge : oRd L D ≤ i := by omega
      have hnw : ¬ (oWrd L D ≤ i) := by
        intro hle
        have hlt2 : i < oWrd L D + (L + 1) := by rw [← hF]; exact hhi
        exact h2 ⟨hle, hlt2⟩
      have hhi' : i < oWrd L D := by omega
      exact encCfg_stable_rd (i := i) (c := c0) (c' := decCfg L D x) rfl hge hhi'

/-! ## 9. No vacuidad: instancias sobre la fila de juguete -/

/-- **Instancia de `branch_outTrue`**: sobre la fila de juguete (`L = 2`, `D = 1`), el bit
`out` de la fila siguiente es `true`. -/
example : (vars (encCfg 2 1 exCfg)
      (asgGates (cfgLen 2 1)
        (asgFlags 2 1 (fun i => if i = oFl 2 1 then BVal.cst true else BVal.bit i)))).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + oFl 2 1) false = true := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_outTrue (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 hrow).2 (oFl 2 1)
    (by decide : oFl 2 1 < cfgLen 2 1)
  rw [List.nil_append] at h
  rw [h, ← encCfg_getD (c := stepI (Instr.doOp Op.outTrue) (decCfg 2 1 (encCfg 2 1 exCfg)))
    (by decide : oFl 2 1 < cfgLen 2 1), encCfg_out]
  rfl

/-- **Instancia de `branch_flipOut`**: `out` vale `true` en la fila de juguete, así que
tras `flipOut` vale `false`. -/
example : (vars (encCfg 2 1 exCfg)
      (asgGates (cfgLen 2 1)
        (asgFlags 2 1 (fun i => if i = oFl 2 1 then BVal.negB (oFl 2 1) else BVal.bit i)))).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + oFl 2 1) false = false := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_flipOut (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 hrow).2 (oFl 2 1)
    (by decide : oFl 2 1 < cfgLen 2 1)
  rw [List.nil_append] at h
  rw [h, ← encCfg_getD (c := stepI (Instr.doOp Op.flipOut) (decCfg 2 1 (encCfg 2 1 exCfg)))
    (by decide : oFl 2 1 < cfgLen 2 1), encCfg_out, decCfg_enc exCfg_wf]
  rfl

/-- **Instancia de `branch_reset`**: tras `reset`, el primer bit del unario `read` (el de
la posición `oRd`) vale `false`. -/
example : (vars (encCfg 2 1 exCfg)
      (asgGates (cfgLen 2 1) (asgCounter 2 1 (oRd 2 1) (fun _ => BVal.cst false)))).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + oRd 2 1) false = false := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_reset (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 hrow).2 (oRd 2 1)
    (by decide : oRd 2 1 < cfgLen 2 1)
  rw [List.nil_append] at h
  rw [h, ← encCfg_getD (c := stepI (Instr.doOp Op.reset) (decCfg 2 1 (encCfg 2 1 exCfg)))
    (by decide : oRd 2 1 < cfgLen 2 1)]
  have hr0 : (stepI (Instr.doOp Op.reset) (decCfg 2 1 (encCfg 2 1 exCfg))).st.read = 0 := rfl
  rw [show oRd 2 1 = oRd 2 1 + 0 from (Nat.add_zero _).symm,
    encCfg_rd (i := 0) (by decide), hr0]
  rfl

end Riveros.Cx
