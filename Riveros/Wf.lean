import Riveros.BranchControl3

/-!
# P14.4 (etapa 4b-6, parte 1) — `WF` preservada por el paso local

La trancha 4 cerró las 38 ramas de instrucción: cada bloque de puertas calcula la fila
siguiente cuando la fila actual es válida. Falta la pieza que cierra el círculo: **el paso
local preserva `WF`**, es decir, la fila siguiente de una fila válida vuelve a ser válida
(`rowOK_stepI`).

## Lo que ya había

`BranchTape.lean` (ronda 41) probó la preservación para las operaciones de cinta (`push`,
`pop`, `clearAux`, `inputToAux`, `swapInAux`, `clearWit`, `witPrependOut`, `readBitPush`).

## Lo que se cierra aquí

1. **`bound_val_le`**: todo `Bound` está acotado por `L` en una configuración `WF`
   (`|input|`, `|aux|` y `read` lo están por definición de `WF`). Es lo que hacía falta para
   `enterB`.
2. **`wf_*` para las 19 operaciones de registro y cursor** que faltaban (`next`, `reset`,
   `readBitToOut`, `readBitNext`, `orReadNext`, `auxHeadToOut`, `witNext`, `resetW`,
   `witBitToFlag`, `readBitToFlag`, `flagTrue`, `flagFalse`, `accFalse`, `orAccWitBit`,
   `orAccNotWitBit`, `andOutAcc`, `outTrue`, `outFalse`, `flipOut`).
3. **`wf_*` para las cuatro formas de control**: `br` (`e ≤ L`), `jmp` (`t ≤ L`),
   `enter k e` (`k ≤ L` y sitio en la pila; para `k = 0` basta `e ≤ L`), `enterB b e`
   (`Bound.val b s ≤ L`, que sale de `WF`, y sitio en la pila), `loopStep e bp`
   (`e, bp ≤ L`).
4. **`Room` / `RoomOp`** y **`wf_stepI`**: una condición de sala por instrucción y el teorema
   que dice que con ella el paso conserva `WF`.
5. **`wf_reachI`**: un tramo `ReachI` con sala en todo punto conserva `WF`.
6. **`rowOK_stepI`** y **`decCfg_step`**: **la fila siguiente de una fila válida es válida**,
   y su decodificación es el paso `stepI`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Fuente: P14.4 etapa 4b-6
(plan `docs/PLAN_PRUEBAS_LEAN.md`).
-/

namespace Riveros.Cx

/-! ## 1. Los `Bound` están acotados en una configuración `WF` -/

/-- Todo `Bound` está acotado por `L` en una configuración `WF`. -/
theorem bound_val_le {L D : Nat} {c : Cfg} (h : WF L D c) (b : Bound) :
    Bound.val b c.st ≤ L := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  cases b with
  | inputLen => exact hinp
  | auxLen => exact hax
  | readPos => exact hrd

/-! ## 2. Las operaciones de registro y cursor que faltaban -/

theorem wf_next {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L)
    (hrd : c.st.read + 1 ≤ L) : WF L D (stepI (Instr.doOp Op.next) c) := by
  obtain ⟨hp, hcs, hmem, hrd', hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_reset {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.reset) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, Nat.zero_le L, hwr, hinp, hwit, hax⟩

theorem wf_readBitToOut {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.readBitToOut) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_readBitNext {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L)
    (haux : c.st.aux.length + 1 ≤ L) (hrd : c.st.read + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.readBitNext) c) := by
  obtain ⟨hp, hcs, hmem, hrd', hwr, hinp, hwit, hax⟩ := h
  refine ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, ?_⟩
  show (c.st.input.getD c.st.read false :: c.st.aux).length ≤ L
  simp only [List.length_cons]
  omega

theorem wf_orReadNext {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L)
    (hrd : c.st.read + 1 ≤ L) : WF L D (stepI (Instr.doOp Op.orReadNext) c) := by
  obtain ⟨hp, hcs, hmem, hrd', hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_auxHeadToOut {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.auxHeadToOut) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_witNext {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L)
    (hwr : c.st.wread + 1 ≤ L) : WF L D (stepI (Instr.doOp Op.witNext) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr', hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_resetW {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.resetW) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, Nat.zero_le L, hinp, hwit, hax⟩

theorem wf_witBitToFlag {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.witBitToFlag) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_readBitToFlag {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.readBitToFlag) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_flagTrue {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.flagTrue) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_flagFalse {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.flagFalse) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_accFalse {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.accFalse) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_orAccWitBit {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.orAccWitBit) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_orAccNotWitBit {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.orAccNotWitBit) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_andOutAcc {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.andOutAcc) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_outTrue {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.outTrue) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_outFalse {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.outFalse) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_flipOut {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.flipOut) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

theorem wf_outAndFlag {L D : Nat} {c : Cfg} (h : WF L D c) (hpc : c.pc + 1 ≤ L) :
    WF L D (stepI (Instr.doOp Op.outAndFlag) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

/-! ## 3. Las cuatro formas de control -/

/-- `br c e` conserva `WF` si el salto `e` cabe y el contador tiene sitio para `+1`. -/
theorem wf_br {L D : Nat} {c : Cfg} (h : WF L D c) (cond : Cond) (e : Nat)
    (hpc : c.pc + 1 ≤ L) (he : e ≤ L) : WF L D (stepI (Instr.br cond e) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  refine ⟨?_, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩
  show (if cond.eval c.st = true then c.pc + 1 else e) ≤ L
  by_cases hb : cond.eval c.st = true
  · rw [ite_eq_left hb]; exact hpc
  · rw [ite_eq_right hb]; exact he

/-- `jmp t` conserva `WF` si `t ≤ L`. -/
theorem wf_jmp {L D : Nat} {c : Cfg} (h : WF L D c) (t : Nat) (ht : t ≤ L) :
    WF L D (stepI (Instr.jmp t) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  exact ⟨ht, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩

/-- `enter k e` conserva `WF`: con `k = 0` basta `e ≤ L`; con `k ≥ 1` hacen falta `k ≤ L` y
sitio en la pila. -/
theorem wf_enter {L D : Nat} {c : Cfg} (h : WF L D c) (k e : Nat) (he : e ≤ L)
    (hpc : c.pc + 1 ≤ L) (hk : k ≤ L) (hroom : c.cs.length + 1 ≤ D) :
    WF L D (stepI (Instr.enter k e) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  have hstep : stepI (Instr.enter k e) c
      = ⟨if k = 0 then e else c.pc + 1, if k = 0 then c.cs else k :: c.cs, c.st⟩ := rfl
  by_cases hk0 : k = 0
  · have hst : stepI (Instr.enter k e) c = ⟨e, c.cs, c.st⟩ := by
      rw [hstep]; simp [hk0]
    rw [hst]
    exact ⟨he, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩
  · have hst : stepI (Instr.enter k e) c = ⟨c.pc + 1, k :: c.cs, c.st⟩ := by
      rw [hstep]; simp [hk0]
    rw [hst]
    refine ⟨hpc, ?_, ?_, hrd, hwr, hinp, hwit, hax⟩
    · simp only [List.length_cons]; omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hk
      · exact hmem x hx

/-- `enterB b e` conserva `WF`: el contador `Bound.val b s` ya está acotado por `WF`. -/
theorem wf_enterB {L D : Nat} {c : Cfg} (h : WF L D c) (b : Bound) (e : Nat) (he : e ≤ L)
    (hpc : c.pc + 1 ≤ L) (hroom : c.cs.length + 1 ≤ D) :
    WF L D (stepI (Instr.enterB b e) c) := by
  have hk : Bound.val b c.st ≤ L := bound_val_le h b
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  have hstep : stepI (Instr.enterB b e) c
      = ⟨if Bound.val b c.st = 0 then e else c.pc + 1,
         if Bound.val b c.st = 0 then c.cs else Bound.val b c.st :: c.cs, c.st⟩ := rfl
  by_cases hk0 : Bound.val b c.st = 0
  · have hst : stepI (Instr.enterB b e) c = ⟨e, c.cs, c.st⟩ := by
      rw [hstep]; simp [hk0]
    rw [hst]
    exact ⟨he, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩
  · have hst : stepI (Instr.enterB b e) c = ⟨c.pc + 1, Bound.val b c.st :: c.cs, c.st⟩ := by
      rw [hstep]; simp [hk0]
    rw [hst]
    refine ⟨hpc, ?_, ?_, hrd, hwr, hinp, hwit, hax⟩
    · simp only [List.length_cons]; omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hk
      · exact hmem x hx

/-- `loopStep e bp` conserva `WF`: la pila sólo pierde su cabeza o la decrementa. -/
theorem wf_loopStep {L D : Nat} {c : Cfg} (h : WF L D c) (e bp : Nat) (he : e ≤ L)
    (hbp : bp ≤ L) : WF L D (stepI (Instr.loopStep e bp) c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  cases hl : c.cs with
  | nil =>
      rw [stepI_loopStep_nil e bp c hl]
      exact ⟨he, Nat.zero_le D, by intro x hx; simp at hx, hrd, hwr, hinp, hwit, hax⟩
  | cons hd tl =>
      have hlen : c.cs.length = tl.length + 1 := by rw [hl]; simp
      by_cases hle : hd ≤ 1
      · rw [stepI_loopStep_exit e bp c hl hle]
        refine ⟨he, ?_, ?_, hrd, hwr, hinp, hwit, hax⟩
        · show tl.length ≤ D; omega
        · intro x hx
          show x ≤ L
          exact hmem x (by rw [hl]; exact List.mem_cons_of_mem _ hx)
      · rw [stepI_loopStep_body e bp c hl hle]
        refine ⟨hbp, ?_, ?_, hrd, hwr, hinp, hwit, hax⟩
        · show ((hd - 1) :: tl).length ≤ D
          simp only [List.length_cons]; omega
        · intro x hx
          show x ≤ L
          simp only [List.mem_cons] at hx
          rcases hx with hx | hx
          · rw [hx]
            have hhd : hd ≤ L := hmem hd (by rw [hl]; simp)
            omega
          · exact hmem x (by rw [hl]; exact List.mem_cons_of_mem _ hx)

/-! ## 4. La condición de sala y el teorema del paso -/

/-- Condición de sala de una operación elemental: lo que hace falta para que no desborde. -/
def RoomOp (L : Nat) : Op → Cfg → Prop
  | Op.push _, c => c.st.aux.length + 1 ≤ L
  | Op.readBitPush, c => c.st.aux.length + 1 ≤ L
  | Op.readBitNext, c => c.st.aux.length + 1 ≤ L ∧ c.st.read + 1 ≤ L
  | Op.next, c => c.st.read + 1 ≤ L
  | Op.orReadNext, c => c.st.read + 1 ≤ L
  | Op.witNext, c => c.st.wread + 1 ≤ L
  | Op.witPrependOut, c => c.st.wit.length + 1 ≤ L
  | _, _ => True

/-- Condición de sala de una instrucción en la configuración `c`. -/
def Room (L D : Nat) (c : Cfg) : Instr → Prop
  | Instr.doOp o => c.pc + 1 ≤ L ∧ RoomOp L o c
  | Instr.br _ e => c.pc + 1 ≤ L ∧ e ≤ L
  | Instr.jmp t => t ≤ L
  | Instr.enter k e => k ≤ L ∧ e ≤ L ∧ c.pc + 1 ≤ L ∧ c.cs.length + 1 ≤ D
  | Instr.enterB _ e => e ≤ L ∧ c.pc + 1 ≤ L ∧ c.cs.length + 1 ≤ D
  | Instr.loopStep e bp => e ≤ L ∧ bp ≤ L

/-- **El paso local preserva `WF`**: con la condición de sala `Room`, `stepI` lleva
configuraciones bien formadas a configuraciones bien formadas. -/
theorem wf_stepI {L D : Nat} {c : Cfg} (h : WF L D c) (i : Instr) (hr : Room L D c i) :
    WF L D (stepI i c) := by
  obtain ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩ := h
  have hW : WF L D c := ⟨hp, hcs, hmem, hrd, hwr, hinp, hwit, hax⟩
  cases i with
  | doOp o =>
      obtain ⟨hpc, ho⟩ := hr
      cases o with
      | push b => exact wf_push hW hpc ho
      | pop => exact wf_pop hW hpc
      | clearAux => exact wf_clearAux hW hpc
      | next => exact wf_next hW hpc ho
      | reset => exact wf_reset hW hpc
      | readBitToOut => exact wf_readBitToOut hW hpc
      | readBitPush => exact wf_readBitPush hW hpc ho
      | readBitNext => exact wf_readBitNext hW hpc ho.1 ho.2
      | orReadNext => exact wf_orReadNext hW hpc ho
      | outTrue => exact wf_outTrue hW hpc
      | outFalse => exact wf_outFalse hW hpc
      | flipOut => exact wf_flipOut hW hpc
      | swapInAux => exact wf_swapInAux hW hpc
      | auxHeadToOut => exact wf_auxHeadToOut hW hpc
      | inputToAux => exact wf_inputToAux hW hpc
      | witNext => exact wf_witNext hW hpc ho
      | resetW => exact wf_resetW hW hpc
      | clearWit => exact wf_clearWit hW hpc
      | witBitToFlag => exact wf_witBitToFlag hW hpc
      | readBitToFlag => exact wf_readBitToFlag hW hpc
      | flagTrue => exact wf_flagTrue hW hpc
      | flagFalse => exact wf_flagFalse hW hpc
      | accFalse => exact wf_accFalse hW hpc
      | orAccWitBit => exact wf_orAccWitBit hW hpc
      | orAccNotWitBit => exact wf_orAccNotWitBit hW hpc
      | andOutAcc => exact wf_andOutAcc hW hpc
      | witPrependOut => exact wf_witPrependOut hW hpc ho
      | outAndFlag => exact wf_outAndFlag hW hpc
  | br cond e =>
      obtain ⟨hpc, he⟩ := hr
      exact wf_br hW cond e hpc he
  | jmp t => exact wf_jmp hW t hr
  | enter k e =>
      obtain ⟨hk, he, hpc, hroom⟩ := hr
      exact wf_enter hW k e he hpc hk hroom
  | enterB b e =>
      obtain ⟨he, hpc, hroom⟩ := hr
      exact wf_enterB hW b e he hpc hroom
  | loopStep e bp =>
      obtain ⟨he, hbp⟩ := hr
      exact wf_loopStep hW e bp he hbp

/-! ## 5. Iteración: un tramo `ReachI` con sala conserva `WF` -/

/-- **Un tramo de ejecución conserva `WF`** si todas sus instrucciones tienen sala. -/
theorem wf_reachI {L D : Nat} {code : Nat → Instr} {lo hi : Nat} {n : Nat}
    {p1 : Nat × List Nat} {s1 : St} {p2 : Nat × List Nat} {s2 : St}
    (hroom : ∀ pc cs s, lo ≤ pc → pc < hi → Room L D ⟨pc, cs, s⟩ (code pc))
    (h : ReachI code lo hi n p1 s1 p2 s2)
    (hwf : WF L D ⟨p1.1, p1.2, s1⟩) :
    WF L D ⟨p2.1, p2.2, s2⟩ := by
  revert hwf
  induction h with
  | zero _ _ => intro hwf; exact hwf
  | @step pc cs s n pc' cs' s' pc1 cs1 s1 c1 hlo hlt histep hlo1 hle1 hrest ih =>
      intro hwf
      have histep' : istepI (code pc) pc cs s = ((pc1, cs1), s1, c1) := histep
      have hs : stepI (code pc) ⟨pc, cs, s⟩ = ⟨pc1, cs1, s1⟩ := by
        simp only [stepI, packCfg, histep']
      have hwf1 : WF L D ⟨pc1, cs1, s1⟩ := by
        rw [← hs]
        exact wf_stepI hwf (code pc) (hroom pc cs s hlo hlt)
      exact ih hwf1

/-! ## 6. Corolario: la fila siguiente de una fila válida es válida -/

/-- **La fila siguiente es válida**: si `x` es una fila válida y la instrucción tiene sala,
`encCfg (stepI i (decCfg x))` vuelve a pasar `rowOK`. -/
theorem rowOK_stepI {L D : Nat} {x : Word} (hrow : rowOK L D x = true) (i : Instr)
    (hr : Room L D (decCfg L D x) i) :
    rowOK L D (encCfg L D (stepI i (decCfg L D x))) = true :=
  rowOK_enc (wf_stepI (wf_decCfg hrow) i hr)

/-- **La decodificación de la fila siguiente es el paso**: `decCfg` recupera exactamente
`stepI` (consecuencia de que `stepI` preserva `WF`). -/
theorem decCfg_step {L D : Nat} {x : Word} (hrow : rowOK L D x = true) (i : Instr)
    (hr : Room L D (decCfg L D x) i) :
    decCfg L D (encCfg L D (stepI i (decCfg L D x))) = stepI i (decCfg L D x) :=
  decCfg_enc (wf_stepI (wf_decCfg hrow) i hr)

/-! ## 7. No vacuidad: instancias sobre la fila de juguete -/

/-- La condición de sala de `loopStep` no depende de la pila: `e, bp ≤ L`. -/
example : Room 2 1 (decCfg 2 1 (encCfg 2 1 exCfg)) (Instr.loopStep 0 0) :=
  ⟨by decide, by decide⟩

/-- **Instancia de `rowOK_stepI`**: la fila siguiente de la fila de juguete tras
`loopStep 0 0` vuelve a ser una fila válida. -/
example : rowOK 2 1 (encCfg 2 1 (stepI (Instr.loopStep 0 0)
      (decCfg 2 1 (encCfg 2 1 exCfg)))) = true :=
  rowOK_stepI (rowOK_enc exCfg_wf) (Instr.loopStep 0 0) ⟨by decide, by decide⟩

/-- **Instancia de `wf_stepI`**: el paso de la fila de juguete por `enterB` (con sitio en la
pila, `D = 2`) está bien formado. -/
example : WF 2 2 (stepI (Instr.enterB Bound.auxLen 0) exCfg) := by
  have hw : WF 2 2 exCfg := by
    refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
    intro k hk
    simp only [exCfg, List.mem_singleton] at hk
    omega
  exact wf_stepI hw (Instr.enterB Bound.auxLen 0) ⟨by decide, by decide, by decide⟩

end Riveros.Cx
