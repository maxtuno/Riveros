import Riveros.StepAssemble

/-!
# P14.4 (etapa 4b-5, parte 4) — El área de ramas instanciada

Las 38 ramas están probadas una a una: cada bloque de puertas calcula
`encCfg (stepI instr)` en la variable `x.length + gs.length + o + i`, donde `o` es el
desplazamiento propio de la forma (`0` para las 28 ramas `doOp` sin lectura, `4*(L+1)+1`
para las ocho de lectura, `1` para las seis formas de `br`, `4*(L+1)` para `br readEnd`,
`1 + 4*stackZone` para `enterB` y `1 + 5*stackZone` para `loopStep`).

Esta parte **instancia el área de ramas**: un único catálogo

- `branchBlk L D B : Instr → List Gate` (el bloque de cada una de las 38 formas),
- `branchOver L D : Instr → Nat` (su desplazamiento, que coincide con la longitud
  sobrante: `|branchBlk i| = cfgLen + branchOver i`),

y el área que los encadena, uno por posición del contador:

- `areaOff L D code j = Σ_{i<j} (cfgLen + branchOver (code i))`,
- `branchArea L D code = [branchBlk L D (cfgLen + areaOff j) (code j)]_{j≤L}`.

## Lo que se cierra

- `branchBlk_length`: `|branchBlk i| = cfgLen + branchOver i` (para `1 ≤ L`);
- **`branchBlk_spec`**: bajo `Room`, el bloque de **cualquiera** de las 38 formas
  calcula `encCfg (stepI i (decCfg x))` en `x.length + gs.length + branchOver i + k`
  y conserva `GateSpec` — es el pegado de los 38 teoremas de rama en un solo teorema;
- `branchArea_getElem`, `branchArea_prefix_len`: el bloque `j` del área y la longitud
  del prefijo `j` (`areaOff j`);
- **`chain_blocks_base`**: variante de `chain_blocks` en la que el bloque `j` tiene su
  base fija (`base j = x.length + |prefijo j|`), que es lo que hace falta cuando los
  bloques llevan constantes de posición;
- **`branchArea_spec`**: el área completa calcula `encCfg (stepI (code j) (decCfg x))`
  para **todo** `j ≤ L` (y conserva `GateWFList`);
- `stepF`, **`stepCircuit`** y **`stepCircuit_spec`**: el circuito de paso completo
  (área de ramas + `cfgLen` capas de despacho + recogida), con la fila siguiente en las
  **últimas `cfgLen` variables**.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Fuente: P14.4 etapa 4b-5
(plan `docs/PLAN_PRUEBAS_LEAN.md`).
-/

namespace Riveros.Cx

/-! ## 1. El catálogo de bloques: una instrucción, un bloque -/

/-- Bloque de la rama `br c e`: según la condición, la forma ya probada. -/
def brBlk (L D B : Nat) (c : Cond) (e : Nat) : List Gate :=
  match c with
  | Cond.outIs b => brCondBlock L D e (oFl L D) B b
  | Cond.flagIs b => brCondBlock L D e (oFl L D + 1) B b
  | Cond.accIs b => brCondBlock L D e (oFl L D + 2) B b
  | Cond.auxEmpty => brBlockList L D e B (oAux L D) (oAux L D)
  | Cond.readLt i =>
      if i = 0 then asgGates (cfgLen L D) (asgJump L D e)
      else brBlockList L D e B (oRd L D + (min i (L + 1) - 1))
        (oRd L D + (min i (L + 1) - 1))
  | Cond.readEnd => brEndBlock L D e B

/-- Bloque de cada una de las 28 ramas `doOp`. -/
def doOpBlk (L D B : Nat) : Op → List Gate
  | Op.push b =>
      asgGates (cfgLen L D) (asgZones L D zId zId zId zId (tapePush L D (BVal.cst b)))
  | Op.pop => asgGates (cfgLen L D) (asgZones L D zId zId zId zId (tapePop L D))
  | Op.clearAux =>
      asgGates (cfgLen L D) (asgZones L D zId zId zId zId (tapeClearAux L D))
  | Op.next =>
      asgGates (cfgLen L D) (asgCounter L D (oRd L D) (fun i => shiftBit (oRd L D) i))
  | Op.reset =>
      asgGates (cfgLen L D) (asgCounter L D (oRd L D) (fun _ => BVal.cst false))
  | Op.readBitToOut =>
      readGates L (oRd L D) (oInp L D + (L + 1)) B
      ++ asgGates (cfgLen L D) (asgMuxBit L D (readVar L B) 0)
  | Op.readBitPush =>
      readGates L (oRd L D) (oInp L D + (L + 1)) B
      ++ asgGates (cfgLen L D) (asgZones L D zId zId zId zId
          (tapePush L D (BVal.bit (readVar L B))))
  | Op.readBitNext =>
      readGates L (oRd L D) (oInp L D + (L + 1)) B
      ++ asgGates (cfgLen L D) (asgZones L D zId (fun i => shiftBit (oRd L D) i) zId zId
          (tapePush L D (BVal.bit (readVar L B))))
  | Op.orReadNext =>
      readGates L (oRd L D) (oInp L D + (L + 1)) B
      ++ asgGates (cfgLen L D) (asgMuxOrRd L D (readVar L B))
  | Op.outTrue =>
      asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D then BVal.cst true else BVal.bit i))
  | Op.outFalse =>
      asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D then BVal.cst false else BVal.bit i))
  | Op.flipOut =>
      asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D then BVal.negB (oFl L D) else BVal.bit i))
  | Op.swapInAux =>
      asgGates (cfgLen L D) (asgZones L D zId zId zId zId (tapeSwap L D))
  | Op.auxHeadToOut =>
      asgGates (cfgLen L D) (asgMuxBit L D (oAux L D + (L + 1)) 0)
  | Op.inputToAux =>
      asgGates (cfgLen L D) (asgZones L D zId zId zId zId (tapeInpToAux L D))
  | Op.witNext =>
      asgGates (cfgLen L D) (asgCounter L D (oWrd L D) (fun i => shiftBit (oWrd L D) i))
  | Op.resetW =>
      asgGates (cfgLen L D) (asgCounter L D (oWrd L D) (fun _ => BVal.cst false))
  | Op.clearWit =>
      asgGates (cfgLen L D) (asgZones L D zId zId zZero zId (tapeClearWit L D))
  | Op.witBitToFlag =>
      readGates L (oWrd L D) (oWit L D + (L + 1)) B
      ++ asgGates (cfgLen L D) (asgMuxBit L D (readVar L B) 1)
  | Op.readBitToFlag =>
      readGates L (oRd L D) (oInp L D + (L + 1)) B
      ++ asgGates (cfgLen L D) (asgMuxBit L D (readVar L B) 1)
  | Op.flagTrue =>
      asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D + 1 then BVal.cst true else BVal.bit i))
  | Op.flagFalse =>
      asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D + 1 then BVal.cst false else BVal.bit i))
  | Op.accFalse =>
      asgGates (cfgLen L D)
        (asgFlags L D (fun i => if i = oFl L D + 2 then BVal.cst false else BVal.bit i))
  | Op.orAccWitBit =>
      readGates L (oWrd L D) (oWit L D + (L + 1)) B
      ++ asgGates (cfgLen L D) (asgRegion L D
          (fun i => if i = oFl L D + 2 then BVal.orB (oFl L D + 2) (readVar L B)
            else BVal.bit i)
          (fun i => BVal.bit i))
  | Op.orAccNotWitBit =>
      readGates L (oWrd L D) (oWit L D + (L + 1)) B
      ++ [Gate.neg (readVar L B)]
      ++ asgGates (cfgLen L D) (asgRegion L D
          (fun i => if i = oFl L D + 2 then BVal.orB (oFl L D + 2) (readVar L B + 1)
            else BVal.bit i)
          (fun i => BVal.bit i))
  | Op.andOutAcc =>
      asgGates (cfgLen L D) (asgFlags L D
        (fun i => if i = oFl L D then BVal.andB (oFl L D) (oFl L D + 2) else BVal.bit i))
  | Op.witPrependOut =>
      asgGates (cfgLen L D)
        (asgZones L D zId zId zZero zId (tapePushWit L D (BVal.bit (oFl L D))))
  | Op.outAndFlag =>
      asgGates (cfgLen L D) (asgFlags L D
        (fun i => if i = oFl L D then BVal.andB (oFl L D) (oFl L D + 1) else BVal.bit i))

/-- El bloque de una instrucción, con base `B` (la posición donde empiezan sus variables
nuevas). -/
def branchBlk (L D B : Nat) : Instr → List Gate
  | Instr.doOp o => doOpBlk L D B o
  | Instr.br c e => brBlk L D B c e
  | Instr.jmp t => asgGates (cfgLen L D) (asgJump L D t)
  | Instr.enter k e =>
      if k = 0 then asgGates (cfgLen L D) (asgJump L D e)
      else asgGates (cfgLen L D) (asgEnterK L D k)
  | Instr.enterB b e => enterBBlock L D B (boundOff L D b) e
  | Instr.loopStep e bp => loopStepBlock L D B e bp

/-! ## 2. El desplazamiento de cada forma -/

/-- Desplazamiento de una rama `doOp`: `4*(L+1)+1` si lee con `readGates`. -/
def doOpOver (L : Nat) : Op → Nat
  | Op.readBitToOut => 4 * (L + 1) + 1
  | Op.readBitToFlag => 4 * (L + 1) + 1
  | Op.readBitPush => 4 * (L + 1) + 1
  | Op.readBitNext => 4 * (L + 1) + 1
  | Op.orReadNext => 4 * (L + 1) + 1
  | Op.witBitToFlag => 4 * (L + 1) + 1
  | Op.orAccWitBit => 4 * (L + 1) + 1
  | Op.orAccNotWitBit => 4 * (L + 1) + 2
  | _ => 0

/-- Desplazamiento de una rama `br`. -/
def brOver (L : Nat) : Cond → Nat
  | Cond.readEnd => 4 * (L + 1)
  | Cond.readLt i => if i = 0 then 0 else 1
  | _ => 1

/-- Desplazamiento de una instrucción. -/
def branchOver (L D : Nat) : Instr → Nat
  | Instr.doOp o => doOpOver L o
  | Instr.br c _ => brOver L c
  | Instr.jmp _ => 0
  | Instr.enter _ _ => 0
  | Instr.enterB _ _ => 1 + 4 * stackZone L D
  | Instr.loopStep _ _ => 1 + 5 * stackZone L D

/-- Longitud del bloque de una instrucción. -/
def branchLen (L D : Nat) (i : Instr) : Nat := cfgLen L D + branchOver L D i

/-! ## 3. Longitud de los bloques -/

theorem doOpBlk_length {L D : Nat} (hL : 1 ≤ L) (B : Nat) (o : Op) :
    (doOpBlk L D B o).length = cfgLen L D + doOpOver L o := by
  have hrg : ∀ a b : Nat, (readGates L a b B).length = 4 * (L + 1) + 1 :=
    fun a b => readGates_length L a b B hL
  cases o <;>
    simp only [doOpBlk, doOpOver, asgGates_length, hrg, List.length_append,
      List.length_singleton] <;>
    omega

theorem brBlk_length {L D : Nat} (hL : 1 ≤ L) (B : Nat) (c : Cond) (e : Nat) :
    (brBlk L D B c e).length = cfgLen L D + brOver L c := by
  cases c with
  | outIs b =>
      cases b <;> simp only [brBlk, brOver, brCondBlock, brBlockList_length] <;> omega
  | flagIs b =>
      cases b <;> simp only [brBlk, brOver, brCondBlock, brBlockList_length] <;> omega
  | accIs b =>
      cases b <;> simp only [brBlk, brOver, brCondBlock, brBlockList_length] <;> omega
  | auxEmpty => simp only [brBlk, brOver, brBlockList_length] <;> omega
  | readLt i =>
      by_cases hi : i = 0
      · have hb : brBlk L D B (Cond.readLt i) e = asgGates (cfgLen L D) (asgJump L D e) := by
          rw [show brBlk L D B (Cond.readLt i) e
              = (if i = 0 then asgGates (cfgLen L D) (asgJump L D e)
                  else brBlockList L D e B (oRd L D + (min i (L + 1) - 1))
                    (oRd L D + (min i (L + 1) - 1))) from rfl]
          rw [ite_eq_left hi]
        rw [hb]
        simp only [brOver, hi, ite_true, asgGates_length]
        omega
      · have hb : brBlk L D B (Cond.readLt i) e
            = brBlockList L D e B (oRd L D + (min i (L + 1) - 1))
                (oRd L D + (min i (L + 1) - 1)) := by
          rw [show brBlk L D B (Cond.readLt i) e
              = (if i = 0 then asgGates (cfgLen L D) (asgJump L D e)
                  else brBlockList L D e B (oRd L D + (min i (L + 1) - 1))
                    (oRd L D + (min i (L + 1) - 1))) from rfl]
          rw [ite_eq_right hi]
        rw [hb]
        simp only [brOver, hi, ite_false, brBlockList_length]
  | readEnd =>
      simp only [brBlk, brOver, brEndBlock_length _ _ _ _ hL]
      omega

theorem branchBlk_length {L D : Nat} (hL : 1 ≤ L) (B : Nat) (i : Instr) :
    (branchBlk L D B i).length = branchLen L D i := by
  cases i with
  | doOp o => exact doOpBlk_length hL B o
  | br c e => exact brBlk_length hL B c e
  | jmp t => simp [branchBlk, branchLen, branchOver, asgGates_length]
  | enter k e =>
      by_cases hk : k = 0
      · have hb : branchBlk L D B (Instr.enter k e)
            = asgGates (cfgLen L D) (asgJump L D e) := by
          rw [show branchBlk L D B (Instr.enter k e)
              = (if k = 0 then asgGates (cfgLen L D) (asgJump L D e)
                  else asgGates (cfgLen L D) (asgEnterK L D k)) from rfl]
          rw [ite_eq_left hk]
        rw [hb]; simp [branchLen, branchOver, asgGates_length]
      · have hb : branchBlk L D B (Instr.enter k e)
            = asgGates (cfgLen L D) (asgEnterK L D k) := by
          rw [show branchBlk L D B (Instr.enter k e)
              = (if k = 0 then asgGates (cfgLen L D) (asgJump L D e)
                  else asgGates (cfgLen L D) (asgEnterK L D k)) from rfl]
          rw [ite_eq_right hk]
        rw [hb]; simp [branchLen, branchOver, asgGates_length]
  | enterB b e =>
      simp only [branchBlk, branchLen, branchOver, enterBBlock_length]; omega
  | loopStep e bp =>
      simp only [branchBlk, branchLen, branchOver, loopStepBlock_length]; omega


/-! ## 4. El área de ramas: un bloque por posición del contador -/

/-- Longitud acumulada de los bloques `0..j-1`. -/
def areaOff (L D : Nat) (code : Nat → Instr) : Nat → Nat
  | 0 => 0
  | j + 1 => areaOff L D code j + branchLen L D (code j)

theorem areaOff_succ (L D : Nat) (code : Nat → Instr) (j : Nat) :
    areaOff L D code (j + 1) = areaOff L D code j + branchLen L D (code j) := rfl

theorem areaOff_mono (L D : Nat) (code : Nat → Instr) {a b : Nat} (h : a ≤ b) :
    areaOff L D code a ≤ areaOff L D code b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 from by omega, areaOff_succ]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Los primeros `j` bloques del área. -/
def branchAreaAux (L D : Nat) (code : Nat → Instr) : Nat → List (List Gate)
  | 0 => []
  | j + 1 =>
      branchAreaAux L D code j
      ++ [branchBlk L D (cfgLen L D + areaOff L D code j) (code j)]

theorem branchAreaAux_succ (L D : Nat) (code : Nat → Instr) (j : Nat) :
    branchAreaAux L D code (j + 1)
      = branchAreaAux L D code j
        ++ [branchBlk L D (cfgLen L D + areaOff L D code j) (code j)] := rfl

theorem branchAreaAux_length (L D : Nat) (code : Nat → Instr) (n : Nat) :
    (branchAreaAux L D code n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [branchAreaAux_succ, List.length_append, List.length_singleton, ih]

/-- El área de ramas: un bloque por cada posición `0..L` del contador. -/
def branchArea (L D : Nat) (code : Nat → Instr) : List (List Gate) :=
  branchAreaAux L D code (L + 1)

theorem branchArea_length (L D : Nat) (code : Nat → Instr) :
    (branchArea L D code).length = L + 1 :=
  branchAreaAux_length L D code (L + 1)

theorem branchAreaAux_flatten_length (L D : Nat) (hL : 1 ≤ L) (code : Nat → Instr) :
    (n : Nat) → ((branchAreaAux L D code n).flatten).length = areaOff L D code n
  | 0 => rfl
  | n + 1 => by
      rw [branchAreaAux_succ, List.flatten_append, List.flatten_singleton, List.length_append,
        branchAreaAux_flatten_length L D hL code n]
      show areaOff L D code n + (branchBlk L D (cfgLen L D + areaOff L D code n) (code n)).length
          = areaOff L D code n + branchLen L D (code n)
      rw [branchBlk_length hL]

theorem branchArea_flatten_length (L D : Nat) (hL : 1 ≤ L) (code : Nat → Instr) :
    ((branchArea L D code).flatten).length = areaOff L D code (L + 1) :=
  branchAreaAux_flatten_length L D hL code (L + 1)

/-- `take` de una lista con un elemento añadido al final. -/
theorem take_append_singleton_le {α : Type} :
    (A : List α) → (b : α) → (j : Nat) → j ≤ A.length →
      (A ++ [b]).take j = A.take j
  | [], b, j, h => by
      have hj : j = 0 := by simp at h; omega
      subst hj
      rfl
  | _ :: _, b, 0, _ => rfl
  | a :: A, b, j + 1, h => by
      rw [List.cons_append, List.take_succ_cons, List.take_succ_cons]
      have h' : j ≤ A.length := by simp at h; omega
      rw [take_append_singleton_le A b j h']

theorem branchAreaAux_take (L D : Nat) (code : Nat → Instr) :
    (n j : Nat) → j ≤ n →
      (branchAreaAux L D code n).take j = branchAreaAux L D code j := by
  intro n
  induction n with
  | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rfl
  | succ n ih =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · have h1 : (branchAreaAux L D code (n + 1)).take j
            = (branchAreaAux L D code n).take j := by
          rw [branchAreaAux_succ]
          exact take_append_singleton_le (branchAreaAux L D code n) _ j
            (by have := branchAreaAux_length L D code n; omega)
        rw [h1, ih j (by omega)]
      · subst heq
        rw [branchAreaAux_succ]
        have hl : (branchAreaAux L D code n
            ++ [branchBlk L D (cfgLen L D + areaOff L D code n) (code n)]).length = n + 1 := by
          rw [List.length_append, List.length_singleton, branchAreaAux_length]
        rw [← hl, List.take_length]

/-- El bloque `j` del área es el bloque de la instrucción `code j`, con base
`cfgLen L D + areaOff j`. -/
theorem branchAreaAux_getElem (L D : Nat) (code : Nat → Instr) :
    (n j : Nat) → (hj : j < (branchAreaAux L D code n).length) →
      (branchAreaAux L D code n)[j]'hj
        = branchBlk L D (cfgLen L D + areaOff L D code j) (code j) := by
  intro n
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
      intro j hj
      have hsucc := branchAreaAux_succ L D code n
      have hjle : j ≤ n := by
        rw [branchAreaAux_length] at hj
        omega
      rcases Nat.lt_or_eq_of_le hjle with hlt | heq
      · have hlt' : j < (branchAreaAux L D code n).length := by
          rw [branchAreaAux_length]; exact hlt
        have hget : (branchAreaAux L D code (n + 1))[j]?
            = (branchAreaAux L D code n)[j]? := by
          rw [hsucc, List.getElem?_append_left hlt']
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hlt'] at hget
        exact (Option.some.inj hget).trans (ih j hlt')
      · subst heq
        have hget : (branchAreaAux L D code (j + 1))[j]?
            = some (branchBlk L D (cfgLen L D + areaOff L D code j) (code j)) := by
          rw [hsucc, List.getElem?_append_right (by simp [branchAreaAux_length])]
          rw [show j - (branchAreaAux L D code j).length = 0 from by
            rw [branchAreaAux_length]; omega]
          rfl
        rw [List.getElem?_eq_getElem hj] at hget
        exact Option.some.inj hget

theorem branchArea_getElem (L D : Nat) (code : Nat → Instr) {j : Nat}
    (hj : j < (branchArea L D code).length) :
    (branchArea L D code)[j]'hj
      = branchBlk L D (cfgLen L D + areaOff L D code j) (code j) :=
  branchAreaAux_getElem L D code (L + 1) j hj

/-! ## 5. Cadena de bloques con base fija -/

/-- **Cadena de bloques con base fija**: si cada bloque `j` calcula la palabra `w j` en su
ventana `base j + o j` (donde `base j = x.length + |prefijo j|`), el `flatten` completo
las calcula todas y conserva `GateWFList`. Es la versión de `chain_blocks` que hace falta
cuando los bloques llevan constantes de posición. -/
theorem chain_blocks_base {L D : Nat} {x : Word}
    (bl : List (List Gate)) (w : Nat → Word) (o base : Nat → Nat)
    (hlen : ∀ j (hj : j < bl.length), o j + cfgLen L D ≤ (bl[j]'hj).length)
    (hbase : ∀ j (_hj : j < bl.length), base j = x.length + (bl.take j).flatten.length)
    (hspec : ∀ j (hj : j < bl.length), GateWFList x (bl.take j).flatten →
      GateWFList x ((bl.take j).flatten ++ bl[j]'hj)
      ∧ ∀ i, i < cfgLen L D →
          (vars x ((bl.take j).flatten ++ bl[j]'hj)).getD (base j + o j + i) false
            = (w j).getD i false) :
    ∀ n, n ≤ bl.length →
      GateWFList x (bl.take n).flatten
      ∧ ∀ j (_hj : j < n) (i : Nat), i < cfgLen L D →
          (vars x (bl.take n).flatten).getD (base j + o j + i) false
            = (w j).getD i false := by
  intro n
  induction n with
  | zero =>
      intro _
      exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k),
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
      intro hn
      have hnlt : n < bl.length := by omega
      have hbn : n ≤ bl.length := by omega
      obtain ⟨hgsA, hvalA⟩ := ih hbn
      obtain ⟨hgsB, hvalB⟩ := hspec n hnlt hgsA
      have hfs : (bl.take (n + 1)).flatten = (bl.take n).flatten ++ bl[n]'hnlt :=
        flatten_take_succ bl n hnlt
      refine ⟨?_, fun j hj i hi => ?_⟩
      · rw [hfs]; exact hgsB
      · rw [hfs]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · have hjnlt : j < bl.length := by omega
          have hidx : base j + o j + i < (vars x (bl.take n).flatten).length := by
            rw [vars_length, hbase j hjnlt]
            have h1 := hlen j hjnlt
            have h2 : (bl.take j).flatten.length + (bl[j]'hjnlt).length
                = (bl.take (j + 1)).flatten.length := by
              rw [flatten_take_succ bl j hjnlt, List.length_append]
            have h3 : (bl.take (j + 1)).flatten.length ≤ (bl.take n).flatten.length :=
              flatten_take_mono bl (show j + 1 ≤ n by omega)
            omega
          rw [vars_append_getD x (bl.take n).flatten (bl[n]'hnlt) _ hidx]
          exact hvalA j (by omega) i hi
        · subst heq
          exact hvalB i hi

/-! ## 6. El pegado de las 38 ramas: el bloque de cualquier instrucción -/

/-- **El bloque de cualquier instrucción**: bajo `Room`, el bloque de cada una de las 38
formas de `Instr` calcula `encCfg (stepI i (decCfg x))` en la ventana
`x.length + gs.length + branchOver i` y conserva `GateSpec`. -/
theorem branchBlk_spec {L D : Nat} (hL : 1 ≤ L) (hD : 1 ≤ D) {x : Word}
    (hrow : rowOK L D x = true) (gs : List Gate) (hgs : GateSpec x gs) (i : Instr)
    (hroom : Room L D (decCfg L D x) i) :
    GateSpec x (gs ++ branchBlk L D (x.length + gs.length) i)
    ∧ ∀ k, (hk : k < cfgLen L D) →
        (vars x (gs ++ branchBlk L D (x.length + gs.length) i)).getD
            (x.length + gs.length + branchOver L D i + k) false
          = encBit L D (stepI i (decCfg L D x)) k := by
  have hwf : WF L D (decCfg L D x) := wf_decCfg hrow
  cases i with
  | doOp o =>
      cases o with
      | push b => exact branch_push x gs hgs L D hL b hrow
      | pop => exact branch_pop x gs hgs L D hL hrow
      | clearAux => exact branch_clearAux x gs hgs L D hL hrow
      | next => exact branch_next x gs hgs L D hrow
      | reset => exact branch_reset x gs hgs L D hrow
      | readBitToOut =>
          obtain ⟨h1, h2⟩ := branch_readBitToOut x gs hgs L D hL hrow
          have hblk : gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.readBitToOut)
              = (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length))
                ++ asgGates (cfgLen L D)
                    (asgMuxBit L D (readVar L (x.length + gs.length)) 0) := by
            rw [show gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.readBitToOut)
                = gs ++ (readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
                    ++ asgGates (cfgLen L D)
                        (asgMuxBit L D (readVar L (x.length + gs.length)) 0)) from rfl]
            simp only [List.append_assoc]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [hblk]; exact h1
          · rw [hblk]
            have hidx : x.length + gs.length + branchOver L D (Instr.doOp Op.readBitToOut) + k
                = x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
                    (x.length + gs.length)).length + k := by
              rw [show branchOver L D (Instr.doOp Op.readBitToOut) = 4 * (L + 1) + 1 from rfl,
                List.length_append,
                readGates_length L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length) hL]
              omega
            rw [hidx]; exact h2 k hk
      | readBitPush =>
          obtain ⟨h1, h2⟩ := branch_readBitPush x gs hgs L D hL hrow
          have hblk : gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.readBitPush)
              = (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length))
                ++ asgGates (cfgLen L D) (asgZones L D zId zId zId zId
                    (tapePush L D (BVal.bit (readVar L (x.length + gs.length))))) := by
            rw [show gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.readBitPush)
                = gs ++ (readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
                    ++ asgGates (cfgLen L D) (asgZones L D zId zId zId zId
                        (tapePush L D (BVal.bit (readVar L (x.length + gs.length)))))) from rfl]
            simp only [List.append_assoc]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [hblk]; exact h1
          · rw [hblk]
            have hidx : x.length + gs.length + branchOver L D (Instr.doOp Op.readBitPush) + k
                = x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
                    (x.length + gs.length)).length + k := by
              rw [show branchOver L D (Instr.doOp Op.readBitPush) = 4 * (L + 1) + 1 from rfl,
                List.length_append,
                readGates_length L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length) hL]
              omega
            rw [hidx]; exact h2 k hk
      | readBitNext =>
          obtain ⟨h1, h2⟩ := branch_readBitNext x gs hgs L D hL hrow
          have hblk : gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.readBitNext)
              = (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length))
                ++ asgGates (cfgLen L D) (asgZones L D zId (fun i => shiftBit (oRd L D) i)
                    zId zId (tapePush L D (BVal.bit (readVar L (x.length + gs.length))))) := by
            rw [show gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.readBitNext)
                = gs ++ (readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
                    ++ asgGates (cfgLen L D) (asgZones L D zId (fun i => shiftBit (oRd L D) i)
                        zId zId (tapePush L D (BVal.bit (readVar L (x.length + gs.length)))))) from rfl]
            simp only [List.append_assoc]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [hblk]; exact h1
          · rw [hblk]
            have hidx : x.length + gs.length + branchOver L D (Instr.doOp Op.readBitNext) + k
                = x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
                    (x.length + gs.length)).length + k := by
              rw [show branchOver L D (Instr.doOp Op.readBitNext) = 4 * (L + 1) + 1 from rfl,
                List.length_append,
                readGates_length L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length) hL]
              omega
            rw [hidx]; exact h2 k hk
      | orReadNext =>
          obtain ⟨h1, h2⟩ := branch_orReadNext x gs hgs L D hL hrow
          have hblk : gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.orReadNext)
              = (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length))
                ++ asgGates (cfgLen L D)
                    (asgMuxOrRd L D (readVar L (x.length + gs.length))) := by
            rw [show gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.orReadNext)
                = gs ++ (readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
                    ++ asgGates (cfgLen L D)
                        (asgMuxOrRd L D (readVar L (x.length + gs.length)))) from rfl]
            simp only [List.append_assoc]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [hblk]; exact h1
          · rw [hblk]
            have hidx : x.length + gs.length + branchOver L D (Instr.doOp Op.orReadNext) + k
                = x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
                    (x.length + gs.length)).length + k := by
              rw [show branchOver L D (Instr.doOp Op.orReadNext) = 4 * (L + 1) + 1 from rfl,
                List.length_append,
                readGates_length L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length) hL]
              omega
            rw [hidx]; exact h2 k hk
      | outTrue => exact branch_outTrue x gs hgs L D hrow
      | outFalse => exact branch_outFalse x gs hgs L D hrow
      | flipOut => exact branch_flipOut x gs hgs L D hrow
      | swapInAux => exact branch_swapInAux x gs hgs L D hL hrow
      | auxHeadToOut => exact branch_auxHeadToOut x gs hgs L D hL hrow
      | inputToAux => exact branch_inputToAux x gs hgs L D hL hrow
      | witNext => exact branch_witNext x gs hgs L D hrow
      | resetW => exact branch_resetW x gs hgs L D hrow
      | clearWit => exact branch_clearWit x gs hgs L D hL hrow
      | witBitToFlag =>
          obtain ⟨h1, h2⟩ := branch_witBitToFlag x gs hgs L D hL hrow
          have hblk : gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.witBitToFlag)
              = (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length))
                ++ asgGates (cfgLen L D)
                    (asgMuxBit L D (readVar L (x.length + gs.length)) 1) := by
            rw [show gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.witBitToFlag)
                = gs ++ (readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)
                    ++ asgGates (cfgLen L D)
                        (asgMuxBit L D (readVar L (x.length + gs.length)) 1)) from rfl]
            simp only [List.append_assoc]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [hblk]; exact h1
          · rw [hblk]
            have hidx : x.length + gs.length + branchOver L D (Instr.doOp Op.witBitToFlag) + k
                = x.length + (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
                    (x.length + gs.length)).length + k := by
              rw [show branchOver L D (Instr.doOp Op.witBitToFlag) = 4 * (L + 1) + 1 from rfl,
                List.length_append,
                readGates_length L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length) hL]
              omega
            rw [hidx]; exact h2 k hk
      | readBitToFlag =>
          obtain ⟨h1, h2⟩ := branch_readBitToFlag x gs hgs L D hL hrow
          have hblk : gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.readBitToFlag)
              = (gs ++ readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length))
                ++ asgGates (cfgLen L D)
                    (asgMuxBit L D (readVar L (x.length + gs.length)) 1) := by
            rw [show gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.readBitToFlag)
                = gs ++ (readGates L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length)
                    ++ asgGates (cfgLen L D)
                        (asgMuxBit L D (readVar L (x.length + gs.length)) 1)) from rfl]
            simp only [List.append_assoc]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [hblk]; exact h1
          · rw [hblk]
            have hidx : x.length + gs.length + branchOver L D (Instr.doOp Op.readBitToFlag) + k
                = x.length + (gs ++ readGates L (oRd L D) (oInp L D + (L + 1))
                    (x.length + gs.length)).length + k := by
              rw [show branchOver L D (Instr.doOp Op.readBitToFlag) = 4 * (L + 1) + 1 from rfl,
                List.length_append,
                readGates_length L (oRd L D) (oInp L D + (L + 1)) (x.length + gs.length) hL]
              omega
            rw [hidx]; exact h2 k hk
      | flagTrue => exact branch_flagTrue x gs hgs L D hrow
      | flagFalse => exact branch_flagFalse x gs hgs L D hrow
      | accFalse => exact branch_accFalse x gs hgs L D hrow
      | orAccWitBit =>
          obtain ⟨h1, h2⟩ := branch_orAccWitBit x gs hgs L D hL hrow
          have hblk : gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.orAccWitBit)
              = (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length))
                ++ asgGates (cfgLen L D) (asgRegion L D
                    (fun i => if i = oFl L D + 2 then
                        BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length))
                      else BVal.bit i)
                    (fun i => BVal.bit i)) := by
            rw [show gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.orAccWitBit)
                = gs ++ (readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)
                    ++ asgGates (cfgLen L D) (asgRegion L D
                        (fun i => if i = oFl L D + 2 then
                            BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length))
                          else BVal.bit i)
                        (fun i => BVal.bit i))) from rfl]
            simp only [List.append_assoc]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [hblk]; exact h1
          · rw [hblk]
            have hidx : x.length + gs.length + branchOver L D (Instr.doOp Op.orAccWitBit) + k
                = x.length + (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
                    (x.length + gs.length)).length + k := by
              rw [show branchOver L D (Instr.doOp Op.orAccWitBit) = 4 * (L + 1) + 1 from rfl,
                List.length_append,
                readGates_length L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length) hL]
              omega
            rw [hidx]; exact h2 k hk
      | orAccNotWitBit =>
          obtain ⟨h1, h2⟩ := branch_orAccNotWitBit x gs hgs L D hL hrow
          have hblk : gs ++ branchBlk L D (x.length + gs.length)
                (Instr.doOp Op.orAccNotWitBit)
              = ((gs ++ readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length))
                  ++ [Gate.neg (readVar L (x.length + gs.length))])
                ++ asgGates (cfgLen L D) (asgRegion L D
                    (fun i => if i = oFl L D + 2 then
                        BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length) + 1)
                      else BVal.bit i)
                    (fun i => BVal.bit i)) := by
            rw [show gs ++ branchBlk L D (x.length + gs.length) (Instr.doOp Op.orAccNotWitBit)
                = gs ++ (readGates L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length)
                    ++ [Gate.neg (readVar L (x.length + gs.length))]
                    ++ asgGates (cfgLen L D) (asgRegion L D
                        (fun i => if i = oFl L D + 2 then
                            BVal.orB (oFl L D + 2) (readVar L (x.length + gs.length) + 1)
                          else BVal.bit i)
                        (fun i => BVal.bit i))) from rfl]
            simp only [List.append_assoc]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [hblk]; exact h1
          · rw [hblk]
            have hidx : x.length + gs.length + branchOver L D (Instr.doOp Op.orAccNotWitBit) + k
                = x.length + (gs ++ readGates L (oWrd L D) (oWit L D + (L + 1))
                    (x.length + gs.length)
                    ++ [Gate.neg (readVar L (x.length + gs.length))]).length + k := by
              rw [show branchOver L D (Instr.doOp Op.orAccNotWitBit) = 4 * (L + 1) + 2 from rfl,
                List.length_append, List.length_singleton, List.length_append,
                readGates_length L (oWrd L D) (oWit L D + (L + 1)) (x.length + gs.length) hL]
              omega
            rw [hidx]; exact h2 k hk
      | andOutAcc => exact branch_andOutAcc x gs hgs L D hrow
      | witPrependOut => exact branch_witPrependOut x gs hgs L D hL hrow
      | outAndFlag => exact branch_outAndFlag x gs hgs L D hrow
  | br c e =>
      have he : e ≤ L := hroom.2
      cases c with
      | outIs b => exact branch_br_outIs b x gs hgs L D hrow e he
      | flagIs b => exact branch_br_flagIs b x gs hgs L D hrow e he
      | accIs b => exact branch_br_accIs b x gs hgs L D hrow e he
      | auxEmpty => exact branch_br_auxEmpty x gs hgs L D hrow e he
      | readLt i =>
          by_cases hi : i = 0
          · subst hi
            have hev : (Cond.readLt 0).eval (decCfg L D x).st = false := by
              show decide ((decCfg L D x).st.read < 0) = false
              exact decide_eq_false (by omega)
            have hstep : stepI (Instr.br (Cond.readLt 0) e) (decCfg L D x)
                = ⟨e, (decCfg L D x).cs, (decCfg L D x).st⟩ := by
              simp [stepI, istepI, packCfg, hev]
            obtain ⟨h1, h2⟩ := branch_jump x gs hgs L D hrow e he
              ⟨e, (decCfg L D x).cs, (decCfg L D x).st⟩ rfl rfl rfl
            refine ⟨h1, fun k hk => ?_⟩
            rw [hstep]
            exact h2 k hk
          · have hread : (decCfg L D x).st.read ≤ L := hwf.2.2.2.1
            by_cases hle : i ≤ L + 1
            · have hi1 : 1 ≤ i := by omega
              have hb : brBlk L D (x.length + gs.length) (Cond.readLt i) e
                  = brBlockList L D e (x.length + gs.length) (oRd L D + (i - 1))
                      (oRd L D + (i - 1)) := by
                rw [show brBlk L D (x.length + gs.length) (Cond.readLt i) e
                    = (if i = 0 then asgGates (cfgLen L D) (asgJump L D e)
                        else brBlockList L D e (x.length + gs.length)
                          (oRd L D + (min i (L + 1) - 1))
                          (oRd L D + (min i (L + 1) - 1))) from rfl]
                rw [ite_eq_right hi]
                have hmin : min i (L + 1) - 1 = i - 1 := by omega
                rw [hmin]
              have hgoal : gs ++ branchBlk L D (x.length + gs.length)
                    (Instr.br (Cond.readLt i) e)
                  = gs ++ brBlockList L D e (x.length + gs.length) (oRd L D + (i - 1))
                      (oRd L D + (i - 1)) := by
                rw [show branchBlk L D (x.length + gs.length) (Instr.br (Cond.readLt i) e)
                    = brBlk L D (x.length + gs.length) (Cond.readLt i) e from rfl, hb]
              rw [hgoal]
              obtain ⟨h1, h2⟩ := branch_br_readLt x gs hgs L D hrow e he i hi1 hle
              refine ⟨h1, fun k hk => ?_⟩
              have hov : branchOver L D (Instr.br (Cond.readLt i) e) = 1 := by
                show brOver L (Cond.readLt i) = 1
                rw [show brOver L (Cond.readLt i)
                    = (if i = 0 then 0 else 1) from rfl, ite_eq_right hi]
              have hidx : x.length + gs.length + branchOver L D (Instr.br (Cond.readLt i) e) + k
                  = x.length + gs.length + 1 + k := by rw [hov]
              rw [hidx]
              exact h2 k hk
            · have hgt : L + 1 < i := by omega
              have hev : (Cond.readLt i).eval (decCfg L D x).st
                  = (Cond.readLt (L + 1)).eval (decCfg L D x).st := by
                show decide ((decCfg L D x).st.read < i)
                  = decide ((decCfg L D x).st.read < L + 1)
                exact decide_congr (by omega)
              have hstep : stepI (Instr.br (Cond.readLt i) e) (decCfg L D x)
                  = stepI (Instr.br (Cond.readLt (L + 1)) e) (decCfg L D x) := by
                simp only [stepI, istepI, packCfg, hev]
              have hb : brBlk L D (x.length + gs.length) (Cond.readLt i) e
                  = brBlockList L D e (x.length + gs.length) (oRd L D + L) (oRd L D + L) := by
                rw [show brBlk L D (x.length + gs.length) (Cond.readLt i) e
                    = (if i = 0 then asgGates (cfgLen L D) (asgJump L D e)
                        else brBlockList L D e (x.length + gs.length)
                          (oRd L D + (min i (L + 1) - 1))
                          (oRd L D + (min i (L + 1) - 1))) from rfl]
                rw [ite_eq_right hi]
                have hmin : min i (L + 1) - 1 = L := by omega
                rw [hmin]
              have hgoal : gs ++ branchBlk L D (x.length + gs.length)
                    (Instr.br (Cond.readLt i) e)
                  = gs ++ brBlockList L D e (x.length + gs.length) (oRd L D + L)
                      (oRd L D + L) := by
                rw [show branchBlk L D (x.length + gs.length) (Instr.br (Cond.readLt i) e)
                    = brBlk L D (x.length + gs.length) (Cond.readLt i) e from rfl, hb]
              rw [hgoal]
              obtain ⟨h1, h2⟩ := branch_br_readLt x gs hgs L D hrow e he (L + 1)
                (by omega) (Nat.le_refl _)
              refine ⟨h1, fun k hk => ?_⟩
              have hov : branchOver L D (Instr.br (Cond.readLt i) e) = 1 := by
                show brOver L (Cond.readLt i) = 1
                rw [show brOver L (Cond.readLt i)
                    = (if i = 0 then 0 else 1) from rfl, ite_eq_right hi]
              have hidx : x.length + gs.length + branchOver L D (Instr.br (Cond.readLt i) e) + k
                  = x.length + gs.length + 1 + k := by rw [hov]
              rw [hidx, hstep]
              exact h2 k hk
      | readEnd =>
          obtain ⟨h1, h2⟩ := branch_br_readEnd x gs hgs L D hrow e he hL
          refine ⟨h1, fun k hk => ?_⟩
          have hidx : x.length + gs.length + branchOver L D (Instr.br Cond.readEnd e) + k
              = x.length + gs.length + (4 * (L + 1) - 1) + 1 + k := by
            rw [show branchOver L D (Instr.br Cond.readEnd e) = 4 * (L + 1) from rfl]
            omega
          rw [hidx]; exact h2 k hk
  | jmp t =>
      have ht : t ≤ L := hroom
      obtain ⟨h1, h2⟩ := branch_jump x gs hgs L D hrow t ht
        ⟨t, (decCfg L D x).cs, (decCfg L D x).st⟩ rfl rfl rfl
      exact ⟨h1, h2⟩
  | enter k e =>
      obtain ⟨hkL, he, _hpc, hcs⟩ := hroom
      by_cases hk : k = 0
      · subst hk
        obtain ⟨h1, h2⟩ := branch_enter0 e x gs hgs L D hrow he
        exact ⟨h1, h2⟩
      · have hk1 : 1 ≤ k := by omega
        obtain ⟨h1, h2⟩ := branch_enter k hk1 e x gs hgs L D hrow hkL hcs
        have hblk : gs ++ branchBlk L D (x.length + gs.length) (Instr.enter k e)
            = gs ++ asgGates (cfgLen L D) (asgEnterK L D k) := by
          rw [show branchBlk L D (x.length + gs.length) (Instr.enter k e)
              = (if k = 0 then asgGates (cfgLen L D) (asgJump L D e)
                  else asgGates (cfgLen L D) (asgEnterK L D k)) from rfl, ite_eq_right hk]
        rw [hblk]
        exact ⟨h1, h2⟩
  | enterB b e =>
      obtain ⟨he, _hpc, hcs⟩ := hroom
      obtain ⟨h1, h2⟩ := branch_enterB b e x gs hgs L D hrow he hcs
      refine ⟨h1, fun k hk => ?_⟩
      have hidx : x.length + gs.length + branchOver L D (Instr.enterB b e) + k
          = x.length + gs.length + 1 + 4 * stackZone L D + k := by
        rw [show branchOver L D (Instr.enterB b e) = 1 + 4 * stackZone L D from rfl]
        omega
      rw [hidx]; exact h2 k hk
  | loopStep e bp =>
      obtain ⟨he, hbp⟩ := hroom
      obtain ⟨h1, h2⟩ := branch_loopStep e bp x gs hgs L D hrow he hbp hL hD
      refine ⟨h1, fun k hk => ?_⟩
      have hidx : x.length + gs.length + branchOver L D (Instr.loopStep e bp) + k
          = x.length + gs.length + 1 + 5 * stackZone L D + k := by
        rw [show branchOver L D (Instr.loopStep e bp) = 1 + 5 * stackZone L D from rfl]
        omega
      rw [hidx]; exact h2 k hk

/-! ## 7. El área completa -/

theorem branchAreaAux_spec {L D : Nat} (hL : 1 ≤ L) (hD : 1 ≤ D) {x : Word}
    (hrow : rowOK L D x = true) (code : Nat → Instr)
    (hroom : ∀ j, j ≤ L → Room L D (decCfg L D x) (code j)) :
    ∀ n, n ≤ L + 1 →
      GateSpec x (branchAreaAux L D code n).flatten
      ∧ ∀ j (_hj : j < n) (k : Nat), k < cfgLen L D →
          (vars x (branchAreaAux L D code n).flatten).getD
              (x.length + areaOff L D code j + branchOver L D (code j) + k) false
            = encBit L D (stepI (code j) (decCfg L D x)) k := by
  intro n
  induction n with
  | zero =>
      intro _
      exact ⟨gateSpec_nil x, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
      intro hn
      obtain ⟨hsp, hval⟩ := ih (by omega)
      have hlenx : x.length = cfgLen L D := rowOK_length hrow
      have hflat : (branchAreaAux L D code (n + 1)).flatten
          = (branchAreaAux L D code n).flatten
            ++ branchBlk L D (cfgLen L D + areaOff L D code n) (code n) := by
        rw [branchAreaAux_succ, List.flatten_append, List.flatten_singleton]
      have hglen : ((branchAreaAux L D code n).flatten).length = areaOff L D code n :=
        branchAreaAux_flatten_length L D hL code n
      have hB : cfgLen L D + areaOff L D code n
          = x.length + ((branchAreaAux L D code n).flatten).length := by
        rw [hglen, hlenx]
      have hnew := branchBlk_spec (L := L) (D := D) hL hD hrow
        ((branchAreaAux L D code n).flatten) hsp (code n) (hroom n (by omega))
      rw [← hB] at hnew
      obtain ⟨hsp2, hval2⟩ := hnew
      rw [hflat]
      refine ⟨hsp2, fun j hj k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · have hidx : x.length + areaOff L D code j + branchOver L D (code j) + k
            < x.length + ((branchAreaAux L D code n).flatten).length := by
          rw [hglen]
          have h1 : areaOff L D code j + branchOver L D (code j) + k
              < areaOff L D code (j + 1) := by
            rw [show areaOff L D code (j + 1)
                = areaOff L D code j + (cfgLen L D + branchOver L D (code j)) from rfl]
            omega
          have h2 : areaOff L D code (j + 1) ≤ areaOff L D code n :=
            areaOff_mono L D code (by omega)
          omega
        rw [vars_append_getD x ((branchAreaAux L D code n).flatten)
            (branchBlk L D (cfgLen L D + areaOff L D code n) (code n))
            _ (by rw [vars_length]; exact hidx)]
        exact hval j hlt k hk
      · subst heq
        rw [hlenx]
        exact hval2 k hk

theorem branchArea_spec {L D : Nat} (hL : 1 ≤ L) (hD : 1 ≤ D) {x : Word}
    (hrow : rowOK L D x = true) (code : Nat → Instr)
    (hroom : ∀ j, j ≤ L → Room L D (decCfg L D x) (code j)) :
    GateWFList x (branchArea L D code).flatten
    ∧ ∀ j, (hj : j < L + 1) → ∀ k, k < cfgLen L D →
        (vars x (branchArea L D code).flatten).getD
            (x.length + areaOff L D code j + branchOver L D (code j) + k) false
          = encBit L D (stepI (code j) (decCfg L D x)) k := by
  obtain ⟨hsp, hval⟩ := branchAreaAux_spec (L := L) (D := D) hL hD hrow code hroom
    (L + 1) (Nat.le_refl _)
  exact ⟨hsp.2, hval⟩

/-! ## 8. El circuito de paso completo -/

/-- La posición (dentro del área) de la salida del bloque de `code t`. -/
def stepF (L D : Nat) (code : Nat → Instr) (t : Nat) : Nat :=
  cfgLen L D + areaOff L D code t + branchOver L D (code t)

/-- **El circuito de paso**: área de ramas + `cfgLen` capas de despacho por el contador +
recogida en las últimas `cfgLen` variables. Depende sólo de `(L, D, code)`. -/
def stepCircuit (L D : Nat) (code : Nat → Instr) : List Gate :=
  (branchArea L D code).flatten
  ++ dispLayers L D (stepF L D code) (cfgLen L D) 0
      (cfgLen L D + (branchArea L D code).flatten.length)
  ++ gatherBlock L D (cfgLen L D + (branchArea L D code).flatten.length)

theorem stepCircuit_length (L D : Nat) (hL : 1 ≤ L) (code : Nat → Instr) :
    (stepCircuit L D code).length
      = areaOff L D code (L + 1) + cfgLen L D * (4 * (L + 1) - 1) + cfgLen L D := by
  have h0 : (branchArea L D code).flatten.length = areaOff L D code (L + 1) :=
    branchArea_flatten_length L D hL code
  rw [stepCircuit]
  simp only [List.length_append, h0, dispLayers_length, gatherBlock_length]

/-- **El circuito de paso, especificado**: sobre una fila válida y con `Room` para todas
las instrucciones del código, el circuito conserva `GateWFList` y su salida (en
`x.length + |área| + cfgLen*(4*(L+1)-1)`) es `encCfg (stepPure code (decCfg x))`. -/
theorem stepCircuit_spec {L D : Nat} (hL : 1 ≤ L) (hD : 1 ≤ D) {x : Word}
    (hrow : rowOK L D x = true) (code : Nat → Instr)
    (hroom : ∀ j, j ≤ L → Room L D (decCfg L D x) (code j)) :
    GateWFList x (stepCircuit L D code)
    ∧ ∀ k, k < cfgLen L D →
        (vars x (stepCircuit L D code)).getD
            (x.length + (branchArea L D code).flatten.length
              + cfgLen L D * (4 * (L + 1) - 1) + k) false
          = (encCfg L D (stepPure code (decCfg L D x))).getD k false := by
  have hlenx : x.length = cfgLen L D := rowOK_length hrow
  have hwf : WF L D (decCfg L D x) := wf_decCfg hrow
  have hwvb : (branchArea L D code).flatten.length = areaOff L D code (L + 1) :=
    branchArea_flatten_length L D hL code
  obtain ⟨hW, hV⟩ := branchArea_spec (L := L) (D := D) hL hD hrow code hroom
  have hf : ∀ t, t < L + 1 → ∀ bit, bit < cfgLen L D →
      stepF L D code t + bit < x.length + (branchArea L D code).flatten.length := by
    intro t ht bit hbit
    rw [hlenx, hwvb]
    have hm : areaOff L D code (t + 1) ≤ areaOff L D code (L + 1) :=
      areaOff_mono L D code (by omega)
    have hs : areaOff L D code t + (cfgLen L D + branchOver L D (code t))
        = areaOff L D code (t + 1) := (areaOff_succ L D code t).symm
    show cfgLen L D + areaOff L D code t + branchOver L D (code t) + bit
        < cfgLen L D + areaOff L D code (L + 1)
    omega
  have hval : ∀ bit, bit < cfgLen L D →
      (vars x (branchArea L D code).flatten).getD
          (stepF L D code (decCfg L D x).pc + bit) false
        = (encCfg L D (stepI (code (decCfg L D x).pc) (decCfg L D x))).getD bit false := by
    intro bit hbit
    have hpc : (decCfg L D x).pc ≤ L := hwf.1
    have h1 := hV (decCfg L D x).pc (by omega) bit hbit
    have hidx : stepF L D code (decCfg L D x).pc + bit
        = x.length + areaOff L D code (decCfg L D x).pc
            + branchOver L D (code (decCfg L D x).pc) + bit := by
      rw [hlenx]; rfl
    rw [hidx, h1, encCfg_getD hbit]
  obtain ⟨hW2, hV2⟩ := step_gates_of_branches (L := L) (D := D) hrow
    (branchArea L D code).flatten hW (stepF L D code)
    (encCfg L D (stepI (code (decCfg L D x).pc) (decCfg L D x))) hf hval
  have hbase : x.length + (branchArea L D code).flatten.length
      = cfgLen L D + (branchArea L D code).flatten.length := by rw [hlenx]
  have hcirc : stepCircuit L D code
      = (branchArea L D code).flatten
        ++ dispLayers L D (stepF L D code) (cfgLen L D) 0
            (x.length + (branchArea L D code).flatten.length)
        ++ gatherBlock L D (x.length + (branchArea L D code).flatten.length) := by
    rw [stepCircuit]
    simp only [hbase]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hcirc]; exact hW2
  · rw [hcirc]
    have hstep : stepI (code (decCfg L D x).pc) (decCfg L D x)
        = stepPure code (decCfg L D x) :=
      (stepPure_eq_stepI (rfl : code (decCfg L D x).pc = code (decCfg L D x).pc)).symm
    rw [hV2 k hk, hstep]


/-! ## 9. Formas derivadas y no vacuidad -/

/-- La salida del circuito de paso son sus **últimas `cfgLen` variables**. -/
theorem stepCircuit_spec_last {L D : Nat} (hL : 1 ≤ L) (hD : 1 ≤ D) {x : Word}
    (hrow : rowOK L D x = true) (code : Nat → Instr)
    (hroom : ∀ j, j ≤ L → Room L D (decCfg L D x) (code j)) :
    GateWFList x (stepCircuit L D code)
    ∧ ∀ k, k < cfgLen L D →
        (vars x (stepCircuit L D code)).getD
            (x.length + ((stepCircuit L D code).length - cfgLen L D) + k) false
          = (encCfg L D (stepPure code (decCfg L D x))).getD k false := by
  obtain ⟨hW, hV⟩ := stepCircuit_spec (L := L) (D := D) hL hD hrow code hroom
  have hlenx : x.length = cfgLen L D := rowOK_length hrow
  have hlen := stepCircuit_length L D hL code
  have h0 : (branchArea L D code).flatten.length = areaOff L D code (L + 1) :=
    branchArea_flatten_length L D hL code
  refine ⟨hW, fun k hk => ?_⟩
  have hidx : x.length + ((stepCircuit L D code).length - cfgLen L D) + k
      = x.length + (branchArea L D code).flatten.length
          + cfgLen L D * (4 * (L + 1) - 1) + k := by
    rw [hlen, h0, Nat.add_sub_cancel]
    omega
  rw [hidx]
  exact hV k hk

/-- La buena formación del circuito de paso en la forma que pide `tableau_rows`
(`cfgLen L D + k` en vez de `x.length + k`). -/
theorem stepCircuit_wf {L D : Nat} (hL : 1 ≤ L) (hD : 1 ≤ D) {x : Word}
    (hrow : rowOK L D x = true) (code : Nat → Instr)
    (hroom : ∀ j, j ≤ L → Room L D (decCfg L D x) (code j)) :
    ∀ k (hk : k < (stepCircuit L D code).length),
      ∀ i ∈ ((stepCircuit L D code)[k]'hk).refs, i < cfgLen L D + k := by
  have hlenx : x.length = cfgLen L D := rowOK_length hrow
  have hW := (stepCircuit_spec (L := L) (D := D) hL hD hrow code hroom).1
  intro k hk i hi
  have h := hW k hk i hi
  rw [hlenx] at h
  exact h

/-- La longitud del bloque de `enterB` es `cfgLen + 1 + 4*stackZone`. -/
example : (branchBlk 2 1 0 (Instr.enterB Bound.auxLen 0)).length
    = cfgLen 2 1 + (1 + 4 * stackZone 2 1) :=
  branchBlk_length (by decide) 0 _

/-- El área de `L = 2` tiene tres bloques (`0..L`). -/
example : (branchArea 2 1 (fun _ => Instr.doOp Op.pop)).length = 3 := by
  rw [branchArea_length]

/-- Con `code = pop` constante cada bloque mide `cfgLen = 32` y el área 96. -/
example : areaOff 2 1 (fun _ => Instr.doOp Op.pop) 3 = 96 := by decide


/-! ## 10. Cota del tamaño del circuito de paso -/

/-- El desplazamiento de **cualquier** instrucción está acotado por
`5 * stackZone + 4 * (L + 1) + 2`. -/
theorem branchOver_le (L D : Nat) (i : Instr) :
    branchOver L D i ≤ 5 * stackZone L D + 4 * (L + 1) + 2 := by
  cases i with
  | doOp o => cases o <;> simp [branchOver, doOpOver] <;> omega
  | br c e =>
      cases c with
      | outIs b => simp [branchOver, brOver]
      | flagIs b => simp [branchOver, brOver]
      | accIs b => simp [branchOver, brOver]
      | auxEmpty => simp [branchOver, brOver]
      | readLt i => by_cases hi : i = 0 <;> simp [branchOver, brOver, hi]
      | readEnd => simp only [branchOver, brOver]; omega
  | jmp t => simp [branchOver]
  | enter k e => simp [branchOver]
  | enterB b e => simp only [branchOver]; omega
  | loopStep e bp => simp only [branchOver]; omega

/-- Longitud acumulada del área, acotada por `n` veces la longitud máxima de bloque. -/
theorem areaOff_le (L D : Nat) (code : Nat → Instr) (M : Nat)
    (hM : ∀ j, branchOver L D (code j) ≤ M) :
    ∀ n, areaOff L D code n ≤ n * (cfgLen L D + M)
  | 0 => Nat.zero_le _
  | n + 1 => by
      rw [areaOff_succ, Nat.succ_mul]
      refine Nat.add_le_add (areaOff_le L D code M hM n) ?_
      have hMn := hM n
      show cfgLen L D + branchOver L D (code n) ≤ cfgLen L D + M
      omega

/-- **Cota polinómica del circuito de paso**: su longitud es a lo sumo
`(L+1) * (cfgLen + 5*stackZone + 4*(L+1) + 2) + cfgLen * (4*(L+1) - 1) + cfgLen`,
cantidad polinómica en `(L, D)` (con `stackZone ≤ cfgLen`). -/
theorem stepCircuit_length_le (L D : Nat) (hL : 1 ≤ L) (code : Nat → Instr) :
    (stepCircuit L D code).length
      ≤ (L + 1) * (cfgLen L D + (5 * stackZone L D + 4 * (L + 1) + 2))
        + cfgLen L D * (4 * (L + 1) - 1) + cfgLen L D := by
  rw [stepCircuit_length L D hL code]
  have hA := areaOff_le L D code (5 * stackZone L D + 4 * (L + 1) + 2)
    (fun j => branchOver_le L D (code j)) (L + 1)
  omega

end Riveros.Cx
