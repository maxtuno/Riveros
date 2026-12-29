import Riveros.Encoding

/-!
# P14.3b — `SAT ∈ NP`: verificador de asignaciones

Instancia: `encInst m F = header (m+1) ++ encCNF (m+1) F` (cabecera unaria con la aridad
`n = m + 1` y la CNF codificada).
Testigo: la asignación `a`, como palabra de `n` bits.

El verificador `satVerifier` tiene tres fases:

1. **Fase A** (`headerPhase = repN Bound.inputLen headerBody`): lee la cabecera unaria y
   deja en `aux` tantas marcas como variables (`n = m+1`); termina con `out = true`.
2. **Fase B**: para cada cláusula (2n bits del cuerpo), reinicia el cursor del testigo,
   evalúa cada literal presente contra el bit del testigo y acumula la satisfacción de
   la cláusula en `flag`; si una cláusula no se satisface, `out := false`.
3. Veredicto: `out`.

En esta primera entrega: definiciones, **fase A** con su corrección, y el cuerpo de la
fase B (evaluación de un literal y de una cláusula). La corrección de la fase B y el
ensamblaje (`InNP satLang`) es el paso siguiente.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib) lo que aparece como `theorem`
sin `sorry`; lo no demostrado se marca como definición de programa (no es una afirmación).
-/

namespace Riveros.Cx

open Riveros.SAT

/-! ## Programas auxiliares -/

/-- Programa que no hace nada (coste 0). -/
def noop : Prog := Prog.rep 0 (Prog.act Op.pop)

theorem noop_run (s : St) : Prog.run noop s = s := rfl

theorem noop_cost (s : St) : Prog.cost noop s = 0 := rfl

/-! ## Fase A: lectura de la cabecera -/

/-- Cuerpo de la fase A: si ya se vio el terminador (`out = true`) no hace nada; si no,
lee un bit con la bandera y, si es `false` (terminador) marca `out := true`, y si es
`true` empuja una marca en `aux`. -/
def headerBody : Prog :=
  Prog.ift (Cond.outIs true) noop
    (Prog.seq (Prog.act Op.readBitToFlag)
      (Prog.seq (Prog.act Op.next)
        (Prog.ift (Cond.flagIs false) (Prog.act Op.outTrue) (Prog.act (Op.push true)))))

/-- Fase A: recorre la entrada (cotizada por `inputLen`) con `headerBody`. -/
def headerPhase : Prog := Prog.repN Bound.inputLen headerBody

/-- Paso de la fase A cuando se lee un `1` (`flag` queda a `true` y se empuja marca). -/
theorem headerBody_step_one {s : St} (hout : s.out = false)
    (hb : s.input.getD s.read false = true) :
    Prog.run headerBody s
      = { s with read := s.read + 1, flag := true, aux := true :: s.aux } := by
  have hb' : s.input[s.read]?.getD false = true := by
    rw [← List.getD_eq_getElem?_getD]; exact hb
  unfold headerBody
  simp [Prog.run, Cond.eval, execOp, hout, hb']

/-- Paso de la fase A cuando se lee el terminador (`0`): `out := true`. -/
theorem headerBody_step_zero {s : St} (hout : s.out = false)
    (hb : s.input.getD s.read false = false) :
    Prog.run headerBody s
      = { s with read := s.read + 1, flag := false, out := true } := by
  have hb' : s.input[s.read]?.getD false = false := by
    rw [← List.getD_eq_getElem?_getD]; exact hb
  unfold headerBody
  simp [Prog.run, Cond.eval, execOp, hout, hb']

/-- Una vez `out = true`, `headerBody` no cambia el estado. -/
theorem headerBody_done {s : St} (hout : s.out = true) :
    Prog.run headerBody s = s := by
  unfold headerBody
  simp [Prog.run, Cond.eval, hout, noop_run]

/-! ## Corrección de la fase A -/

/-- Iteración de `headerBody` mientras no se ha visto el terminador. -/
theorem headerPhase_iter_le (m : Nat) (F : CNF (m + 1)) (w : Word) :
    ∀ k : Nat, k ≤ m + 1 →
      (iter k (Prog.run headerBody) (initSt (encInst m F) w)).out = false
      ∧ (iter k (Prog.run headerBody) (initSt (encInst m F) w)).read = k
      ∧ (iter k (Prog.run headerBody) (initSt (encInst m F) w)).aux
          = List.replicate k true
      ∧ (iter k (Prog.run headerBody) (initSt (encInst m F) w)).input = encInst m F
      ∧ (iter k (Prog.run headerBody) (initSt (encInst m F) w)).wit = w := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
      intro hk
      obtain ⟨hout, hread, haux, hinput, hwit⟩ := ih (by omega)
      have hstep : iter (k + 1) (Prog.run headerBody) (initSt (encInst m F) w)
          = Prog.run headerBody (iter k (Prog.run headerBody) (initSt (encInst m F) w)) :=
        iter_succ k _ _
      have hbit : (iter k (Prog.run headerBody) (initSt (encInst m F) w)).input.getD
            (iter k (Prog.run headerBody) (initSt (encInst m F) w)).read false = true := by
        rw [hread, hinput]
        exact encInst_getD_header m F (by omega)
      rw [hstep, headerBody_step_one hout hbit]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact hout
      · rw [hread]
      · rw [haux, List.replicate_succ]
      · exact hinput
      · exact hwit

/-- En el paso `m + 2` se lee el terminador y `out` pasa a `true`. -/
theorem headerPhase_iter_terminator (m : Nat) (F : CNF (m + 1)) (w : Word) :
    iter (m + 2) (Prog.run headerBody) (initSt (encInst m F) w)
      = { (iter (m + 1) (Prog.run headerBody) (initSt (encInst m F) w)) with
          read := m + 2, flag := false, out := true } := by
  have hstep : iter (m + 2) (Prog.run headerBody) (initSt (encInst m F) w)
      = Prog.run headerBody (iter (m + 1) (Prog.run headerBody) (initSt (encInst m F) w)) :=
    iter_succ (m + 1) _ _
  obtain ⟨hout, hread, _, hinput, _⟩ :=
    headerPhase_iter_le m F w (m + 1) (Nat.le_refl _)
  have hbit : (iter (m + 1) (Prog.run headerBody) (initSt (encInst m F) w)).input.getD
        (iter (m + 1) (Prog.run headerBody) (initSt (encInst m F) w)).read false = false := by
    rw [hread, hinput]
    exact encInst_getD_terminator m F
  rw [hstep, headerBody_step_zero hout hbit, hread]

/-- **Corrección de la fase A**: tras ella, `out = true`, `read = m + 2`,
`aux = replicate (m+1) true` y la entrada y el testigo están intactos. -/
theorem headerPhase_spec (m : Nat) (F : CNF (m + 1)) (w : Word)
    (hlen : m + 2 ≤ (encInst m F).length) :
    (Prog.run headerPhase (initSt (encInst m F) w)).out = true
    ∧ (Prog.run headerPhase (initSt (encInst m F) w)).read = m + 2
    ∧ (Prog.run headerPhase (initSt (encInst m F) w)).aux
        = List.replicate (m + 1) true
    ∧ (Prog.run headerPhase (initSt (encInst m F) w)).input = encInst m F
    ∧ (Prog.run headerPhase (initSt (encInst m F) w)).wit = w := by
  -- `headerPhase` itera `|input|` veces; a partir de `m+2` el estado ya no cambia
  have hiter : ∀ j : Nat, iter (m + 2 + j) (Prog.run headerBody) (initSt (encInst m F) w)
      = iter (m + 2) (Prog.run headerBody) (initSt (encInst m F) w) := by
    intro j
    induction j with
    | zero => rfl
    | succ i ih =>
        rw [show m + 2 + (i + 1) = (m + 2 + i) + 1 from by omega, iter_succ, ih]
        have hout : (iter (m + 2) (Prog.run headerBody) (initSt (encInst m F) w)).out = true := by
          rw [headerPhase_iter_terminator]
        rw [headerBody_done hout]
  have hlen' : (encInst m F).length = m + 2 + ((encInst m F).length - (m + 2)) := by omega
  have hgoal : Prog.run headerPhase (initSt (encInst m F) w)
      = iter (encInst m F).length (Prog.run headerBody) (initSt (encInst m F) w) := rfl
  rw [hgoal, hlen', hiter, headerPhase_iter_terminator]
  obtain ⟨hout, hread, haux, hinput, hwit⟩ :=
    headerPhase_iter_le m F w (m + 1) (Nat.le_refl _)
  exact ⟨rfl, rfl, haux, hinput, hwit⟩

/-! ## Fase B: comprobación de las cláusulas -/

/-- Variable presente en la cláusula: lee el bit de signo, lo usa para elegir el literal
(`orAccNotWitBit` si es negativo) y acumula la satisfacción en `acc`. El operador
`acc := acc || (signo ^^ bit del testigo)` es exactamente «el literal es verdadero». -/
def varPresent : Prog :=
  Prog.seq (Prog.act Op.readBitToFlag)
    (Prog.seq (Prog.act Op.next)
      (Prog.ift (Cond.flagIs true) (Prog.act Op.orAccNotWitBit)
        (Prog.act Op.orAccWitBit)))

/-- Un paso por variable: lee el bit de presencia; si está ausente se salta el segundo
bit (`ff` en la codificación), si está presente evalúa el literal (`varPresent`); en
ambos casos avanza el cursor del testigo (`witNext`, para que `wread` coincida con el
índice de la variable). Cada variable consume exactamente 2 bits. -/
def varBody : Prog :=
  Prog.seq (Prog.act Op.readBitToFlag)
    (Prog.seq (Prog.act Op.next)
      (Prog.seq (Prog.ift (Cond.flagIs false) (Prog.act Op.next) varPresent)
        (Prog.act Op.witNext)))

/-- Paso de cláusula: reinicia el cursor del testigo y el acumulador, recorre los `n`
literales (`repN Bound.auxLen` con `|aux| = n`), y si la cláusula no quedó satisfecha
pone `out := false`. -/
def clauseStep : Prog :=
  Prog.seq (Prog.act Op.resetW)
    (Prog.seq (Prog.act Op.accFalse)
      (Prog.seq (Prog.repN Bound.auxLen varBody)
        (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse))))

/-- Cuerpo del bucle de la fase B: mientras no se acabe la entrada, un paso de cláusula. -/
def bodyB : Prog := Prog.ift Cond.readEnd noop clauseStep

/-- Fase B: recorre la entrada con `bodyB` (cotizada por `inputLen`). -/
def phaseB : Prog := Prog.repN Bound.inputLen bodyB

/-- **El verificador**: fase A (aridad) y fase B (cláusulas). Acepta sii `out = true`. -/
def satVerifier : Prog := Prog.seq headerPhase phaseB

/-! ## Lemas de paso de la fase B -/

/-- Variable ausente: no toca `acc`, avanza `read` en 1 y `wread` en 1. -/
theorem varBody_absent {s : St} (hp : s.input.getD s.read false = false) :
    Prog.run varBody s
      = { s with read := s.read + 2, flag := false, wread := s.wread + 1 } := by
  have hp' : s.input[s.read]?.getD false = false := by
    rw [← List.getD_eq_getElem?_getD]; exact hp
  unfold varBody varPresent
  simp [Prog.run, Cond.eval, execOp, hp', noop_run]

/-- Variable presente con signo `b`: `acc` se actualiza con `b ^^ (bit del testigo)`
(el literal es verdadero sii el signo difiere del bit de la variable), `read` avanza 2,
`wread` avanza 1. -/
theorem varBody_present {s : St} {b : Bool}
    (hp : s.input.getD s.read false = true)
    (hs : s.input.getD (s.read + 1) false = b) :
    Prog.run varBody s
      = { s with read := s.read + 2, flag := b, wread := s.wread + 1, acc := (s.acc || (b ^^ s.wit.getD s.wread false)) } := by
  have hp' : s.input[s.read]?.getD false = true := by
    rw [← List.getD_eq_getElem?_getD]; exact hp
  have hs' : s.input[s.read + 1]?.getD false = b := by
    rw [← List.getD_eq_getElem?_getD]; exact hs
  unfold varBody varPresent
  cases b <;> simp [Prog.run, Cond.eval, execOp, hp', hs', noop_run]

/-- Un paso de `bodyB` con la entrada aún sin consumir es un paso de cláusula. -/
theorem bodyB_step {s : St} (hlt : s.read < s.input.length) :
    Prog.run bodyB s = Prog.run clauseStep s := by
  unfold bodyB
  have h1 : decide (s.input.length ≤ s.read) = false := decide_eq_false (by omega)
  simp [Prog.run, Cond.eval, h1]

/-! ## Cotas de coste de la fase B -/

/-- `varPresent` cuesta exactamente 4. -/
theorem varPresent_cost (s : St) : Prog.cost varPresent s = 4 := by
  unfold varPresent
  simp [Prog.cost]

/-- `varPresent` cuesta a lo sumo 5. -/
theorem varPresent_cost_le (s : St) : Prog.cost varPresent s ≤ 5 := by
  rw [varPresent_cost]; omega

/-- `varBody` cuesta 4 si la variable está ausente y 8 si está presente. -/
theorem varBody_cost_absent {s : St} (hp : s.input.getD s.read false = false) :
    Prog.cost varBody s = 5 := by
  have hp' : s.input[s.read]?.getD false = false := by
    rw [← List.getD_eq_getElem?_getD]; exact hp
  have hfl : ((Prog.act Op.next).run ((Prog.act Op.readBitToFlag).run s)).flag = false := hp'
  unfold varBody
  simp [Prog.cost, Cond.eval, hfl, noop_cost, varPresent_cost]

theorem varBody_cost_present {s : St} {b : Bool}
    (hp : s.input.getD s.read false = true)
    (_hs : s.input.getD (s.read + 1) false = b) :
    Prog.cost varBody s = 8 := by
  have hp' : s.input[s.read]?.getD false = true := by
    rw [← List.getD_eq_getElem?_getD]; exact hp
  have hfl : ((Prog.act Op.next).run ((Prog.act Op.readBitToFlag).run s)).flag = true := hp'
  unfold varBody
  simp [Prog.cost, Cond.eval, hfl, noop_cost, varPresent_cost]

/-- `varBody` cuesta a lo sumo 8. -/
theorem varBody_cost_le (s : St) : Prog.cost varBody s ≤ 8 := by
  by_cases hp : s.input.getD s.read false = true
  · cases hs : s.input.getD (s.read + 1) false <;>
      rw [varBody_cost_present hp hs] <;> omega
  · have hp' : s.input.getD s.read false = false := by
      cases h : s.input.getD s.read false <;> simp_all
    rw [varBody_cost_absent hp']
    omega

/-- `varBody` avanza `read` exactamente en 2 (ausente o presente). -/
theorem varBody_read {s : St} : (Prog.run varBody s).read = s.read + 2 := by
  by_cases hp : s.input.getD s.read false = true
  · cases hs : s.input.getD (s.read + 1) false <;>
      rw [varBody_present hp hs]
  · have hp' : s.input.getD s.read false = false := by
      cases h : s.input.getD s.read false <;> simp_all
    rw [varBody_absent hp']

/-- `varBody` no toca la entrada, el testigo, `out` ni `aux`. -/
theorem varBody_preserves {s : St} :
    (Prog.run varBody s).input = s.input
    ∧ (Prog.run varBody s).wit = s.wit
    ∧ (Prog.run varBody s).out = s.out
    ∧ (Prog.run varBody s).aux = s.aux := by
  by_cases hb : s.input.getD s.read false = true
  · cases hs : s.input.getD (s.read + 1) false <;>
      rw [varBody_present hb hs] <;> simp
  · have hb' : s.input.getD s.read false = false := by
      cases h : s.input.getD s.read false <;> simp_all
    rw [varBody_absent hb']
    simp

/-- `varBody` no toca la pila `aux`. -/
theorem varBody_aux {s : St} : (Prog.run varBody s).aux = s.aux :=
  (varBody_preserves (s := s)).2.2.2

/-- Coste del bucle `repN Bound.auxLen varBody` cuando `|aux| = n`: a lo sumo `8n`. -/
theorem varLoop_cost_le (n : Nat) (s : St) (haux : s.aux.length = n) :
    Prog.cost (Prog.repN Bound.auxLen varBody) s ≤ 8 * n := by
  show iterCost s.aux.length (Prog.run varBody) (Prog.cost varBody) s ≤ 8 * n
  rw [haux]
  have h := iterCost_le n (Prog.run varBody) (Prog.cost varBody) 8 varBody_cost_le s
  omega

/-- El bucle de variables deja `read` en `read + 2n`, no toca `aux`, `input`, `wit` y
conserva el testigo. -/
theorem varLoop_read (n : Nat) (s : St) (haux : s.aux.length = n)
    (hread : s.read + 2 * n ≤ s.input.length) :
    (Prog.run (Prog.repN Bound.auxLen varBody) s).read = s.read + 2 * n
    ∧ (Prog.run (Prog.repN Bound.auxLen varBody) s).aux = s.aux
    ∧ (Prog.run (Prog.repN Bound.auxLen varBody) s).input = s.input
    ∧ (Prog.run (Prog.repN Bound.auxLen varBody) s).wit = s.wit
    ∧ (Prog.run (Prog.repN Bound.auxLen varBody) s).out = s.out := by
  have hgen : ∀ k : Nat, k ≤ n →
      (iter k (Prog.run varBody) s).read = s.read + 2 * k
      ∧ (iter k (Prog.run varBody) s).aux = s.aux
      ∧ (iter k (Prog.run varBody) s).input = s.input
      ∧ (iter k (Prog.run varBody) s).wit = s.wit
      ∧ (iter k (Prog.run varBody) s).out = s.out := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ i ih =>
        intro hk
        obtain ⟨hr, ha, hi, hw, ho⟩ := ih (by omega)
        have hstep : iter (i + 1) (Prog.run varBody) s
            = Prog.run varBody (iter i (Prog.run varBody) s) := iter_succ i _ _
        rw [hstep]
        -- el estado tras `i` pasos tiene `read = s.read + 2i < |input|`
        have hlt : (iter i (Prog.run varBody) s).read
            < (iter i (Prog.run varBody) s).input.length := by
          rw [hr, hi]
          omega
        -- se distingue si la variable está presente o ausente
        have hauxi : (iter i (Prog.run varBody) s).aux.length = n := by
          rw [ha, haux]
        cases hb : (iter i (Prog.run varBody) s).input.getD
            (iter i (Prog.run varBody) s).read false with
        | false =>
            rw [varBody_absent hb]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · show (iter i (Prog.run varBody) s).read + 2 = s.read + 2 * (i + 1)
              rw [hr]; omega
            · show (iter i (Prog.run varBody) s).aux = s.aux
              exact ha
            · show (iter i (Prog.run varBody) s).input = s.input
              exact hi
            · show (iter i (Prog.run varBody) s).wit = s.wit
              exact hw
            · show (iter i (Prog.run varBody) s).out = s.out
              exact ho
        | true =>
            cases hs : (iter i (Prog.run varBody) s).input.getD
                ((iter i (Prog.run varBody) s).read + 1) false with
            | false =>
                rw [varBody_present hb hs]
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · show (iter i (Prog.run varBody) s).read + 2 = s.read + 2 * (i + 1)
                  rw [hr]; omega
                · show (iter i (Prog.run varBody) s).aux = s.aux
                  exact ha
                · show (iter i (Prog.run varBody) s).input = s.input
                  exact hi
                · show (iter i (Prog.run varBody) s).wit = s.wit
                  exact hw
                · show (iter i (Prog.run varBody) s).out = s.out
                  exact ho
            | true =>
                rw [varBody_present hb hs]
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · show (iter i (Prog.run varBody) s).read + 2 = s.read + 2 * (i + 1)
                  rw [hr]; omega
                · show (iter i (Prog.run varBody) s).aux = s.aux
                  exact ha
                · show (iter i (Prog.run varBody) s).input = s.input
                  exact hi
                · show (iter i (Prog.run varBody) s).wit = s.wit
                  exact hw
                · show (iter i (Prog.run varBody) s).out = s.out
                  exact ho
  obtain ⟨h1, h2, h3, h4, h5⟩ := hgen n (Nat.le_refl n)
  show (iter s.aux.length (Prog.run varBody) s).read = s.read + 2 * n
      ∧ (iter s.aux.length (Prog.run varBody) s).aux = s.aux
      ∧ (iter s.aux.length (Prog.run varBody) s).input = s.input
      ∧ (iter s.aux.length (Prog.run varBody) s).wit = s.wit
      ∧ (iter s.aux.length (Prog.run varBody) s).out = s.out
  rw [haux]
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## Bits de una cláusula codificada y verdad de sus literales -/

/-- Verdad del literal en la variable 0 (`false` si la variable está ausente). -/
def headLit {n : Nat} (C : Clause (n + 1)) (a : Assignment (n + 1)) : Bool :=
  match C 0 with
    | none => false
    | some s => !litFalse s (a 0)

/-- Lista de verdades de los literales de `C` en `a` (longitud `n`). -/
def litList : {n : Nat} → Clause n → Assignment n → List Bool
  | 0, _, _ => []
  | n + 1, C, a =>
      headLit C a :: litList (fun i => C i.succ) (fun i => a i.succ)

theorem litList_length : (n : Nat) → (C : Clause n) → (a : Assignment n) →
    (litList C a).length = n
  | 0, _, _ => rfl
  | n + 1, C, a => by
      show (headLit C a :: litList (fun i => C i.succ) (fun i => a i.succ)).length = n + 1
      rw [List.length_cons, litList_length n (fun i => C i.succ) (fun i => a i.succ)]

/-- OR de los primeros `k` literales: `true` si alguno de los `k` primeros es verdadero. -/
def anyLt {n : Nat} (C : Clause n) (a : Assignment n) (k : Nat) : Bool :=
  ((litList C a).take k).any (fun b => b)

theorem anyLt_zero {n : Nat} (C : Clause n) (a : Assignment n) : anyLt C a 0 = false := rfl

/-- Paso: `anyLt (k+1) = headLit || anyLt_tail k`. -/
theorem anyLt_succ {n : Nat} (C : Clause (n + 1)) (a : Assignment (n + 1)) (k : Nat) :
    anyLt C a (k + 1)
      = (headLit C a || anyLt (fun i => C i.succ) (fun i => a i.succ) k) := by
  show (((headLit C a :: litList (fun i => C i.succ) (fun i => a i.succ)).take (k + 1)).any
      (fun b => b)) = _
  rw [List.take_succ_cons, List.any_cons]
  rfl

/-- **`¬ clauseFalse` es el OR de las verdades de los literales presentes.** -/
theorem clauseFalse_eq_not_anyLt : (n : Nat) → (C : Clause n) → (a : Assignment n) →
    clauseFalse C a = !(anyLt C a n)
  | 0, C, a => rfl
  | n + 1, C, a => by
      have ih := clauseFalse_eq_not_anyLt n (fun i => C i.succ) (fun i => a i.succ)
      have hcf : clauseFalse C a
          = ((match C 0 with
              | none => true
              | some s => litFalse s (a 0))
            && clauseFalse (fun i => C i.succ) (fun i => a i.succ)) := rfl
      rw [hcf, ih, anyLt_succ C a n]
      cases hC0 : C 0 with
      | none =>
          have hh : headLit C a = false := by
            show (match C 0 with | none => false | some s => !litFalse s (a 0)) = false
            rw [hC0]
          rw [hh]
          cases anyLt (fun i => C i.succ) (fun i => a i.succ) n <;> rfl
      | some s =>
          have hh : headLit C a = !litFalse s (a 0) := by
            show (match C 0 with | none => false | some s => !litFalse s (a 0))
              = !litFalse s (a 0)
            rw [hC0]
          rw [hh, Bool.not_or, Bool.not_not]

/-- El OR de todos los literales de `C` en `a`. -/
theorem anyLt_full {n : Nat} (C : Clause n) (a : Assignment n) :
    anyLt C a n = ((litList C a).any (fun b => b)) := by
  show ((litList C a).take n).any (fun b => b) = ((litList C a).any (fun b => b))
  rw [List.take_of_length_le (Nat.le_of_eq (litList_length n C a))]

theorem clauseFalse_eq_not_anyLit {n : Nat} (C : Clause n) (a : Assignment n) :
    clauseFalse C a = !((litList C a).any (fun b => b)) := by
  rw [clauseFalse_eq_not_anyLt, anyLt_full]

/-! ## Bits de `encClause` -/

theorem encClause_cons_none {n : Nat} {C : Clause (n + 1)} (h : C 0 = none) :
    encClause (n + 1) C = false :: false :: encClause n (fun i => C i.succ) := by
  show (match C 0 with
    | none => false :: false :: encClause n (fun i => C i.succ)
    | some s => true :: bitOfSign s :: encClause n (fun i => C i.succ)) = _
  rw [h]

theorem encClause_cons_some {n : Nat} {C : Clause (n + 1)} {s : Sign} (h : C 0 = some s) :
    encClause (n + 1) C = true :: bitOfSign s :: encClause n (fun i => C i.succ) := by
  show (match C 0 with
    | none => false :: false :: encClause n (fun i => C i.succ)
    | some s => true :: bitOfSign s :: encClause n (fun i => C i.succ)) = _
  rw [h]

/-- `getD` de una terna `a :: b :: rest`. -/
theorem getD_cons2 (a b : Bool) (rest : Word) :
    ∀ k : Nat, (a :: b :: rest).getD k false
      = (if k = 0 then a else if k = 1 then b else rest.getD (k - 2) false)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      show (b :: rest).getD (k + 1) false = rest.getD (k + 2 - 2) false
      show rest.getD k false = rest.getD (k + 2 - 2) false
      rfl

theorem getD_cons2_even (a b : Bool) (rest : Word) (k : Nat) :
    (a :: b :: rest).getD (2 * k + 2) false = rest.getD (2 * k) false := by
  rw [getD_cons2 a b rest]
  have h1 : ¬ (2 * k + 2 = 0) := by omega
  have h2 : ¬ (2 * k + 2 = 1) := by omega
  rw [if_neg h1, if_neg h2]
  congr 1

theorem getD_cons2_odd (a b : Bool) (rest : Word) (k : Nat) :
    (a :: b :: rest).getD (2 * k + 3) false = rest.getD (2 * k + 1) false := by
  rw [getD_cons2 a b rest]
  have h1 : ¬ (2 * k + 3 = 0) := by omega
  have h2 : ¬ (2 * k + 3 = 1) := by omega
  rw [if_neg h1, if_neg h2]
  congr 1

/-- **Bits de una cláusula codificada**: el bit `2i` es la presencia del literal `i` y el
bit `2i+1` su signo. -/
theorem encClause_getD : (n : Nat) → (C : Clause n) → (i : Nat) → (hi : i < n) →
    (encClause n C).getD (2 * i) false
        = (match C ⟨i, hi⟩ with | none => false | some _ => true)
    ∧ (encClause n C).getD (2 * i + 1) false
        = (match C ⟨i, hi⟩ with | none => false | some s => bitOfSign s)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, C, 0, hi => by
      have h0 : C ⟨0, hi⟩ = C 0 := rfl
      cases hC : C 0 with
      | none =>
          rw [encClause_cons_none (C := C) hC]
          constructor
          · rw [h0, hC]; rfl
          · rw [h0, hC]; rfl
      | some s =>
          rw [encClause_cons_some (C := C) hC]
          constructor
          · rw [h0, hC]; rfl
          · rw [h0, hC]; rfl
  | n + 1, C, i + 1, hi => by
      have hi' : i < n := by omega
      have ih := encClause_getD n (fun j => C j.succ) i hi'
      have hspec : C ⟨i + 1, hi⟩ = (fun j : Fin n => C j.succ) ⟨i, hi'⟩ := rfl
      constructor
      · have hg : (encClause (n + 1) C).getD (2 * (i + 1)) false
            = (encClause n (fun j => C j.succ)).getD (2 * i) false := by
          have hexp : 2 * (i + 1) = 2 * i + 2 := by omega
          rw [hexp]
          cases hC : C 0 with
          | none =>
              rw [encClause_cons_none (C := C) hC]
              exact getD_cons2_even false false _ i
          | some s =>
              rw [encClause_cons_some (C := C) hC]
              exact getD_cons2_even true (bitOfSign s) _ i
        rw [hg, ih.1, hspec]
      · have hg : (encClause (n + 1) C).getD (2 * (i + 1) + 1) false
            = (encClause n (fun j => C j.succ)).getD (2 * i + 1) false := by
          have hexp : 2 * (i + 1) + 1 = 2 * i + 3 := by omega
          rw [hexp]
          cases hC : C 0 with
          | none =>
              rw [encClause_cons_none (C := C) hC]
              exact getD_cons2_odd false false _ i
          | some s =>
              rw [encClause_cons_some (C := C) hC]
              exact getD_cons2_odd true (bitOfSign s) _ i
        rw [hg, ih.2, hspec]

/-- `getD` de una palabra con prefijo: `(pre ++ rest).getD (|pre| + k) = rest.getD k`. -/
theorem getD_shift (pre rest : Word) (k : Nat) :
    (pre ++ rest).getD (pre.length + k) false = rest.getD k false := by
  rw [getD_append_ge _ _ (pre.length + k) (Nat.le_add_right _ _)]
  congr 1
  omega

/-- El `i`-ésimo elemento de `litList` es la verdad del literal `i`. -/
theorem litList_getD : (n : Nat) → (C : Clause n) → (a : Assignment n) →
    ∀ (i : Nat) (hi : i < n),
      (litList C a).getD i false
        = (match C ⟨i, hi⟩ with
            | none => false
            | some s => !litFalse s (a ⟨i, hi⟩))
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, C, a, 0, hi => by
      show (headLit C a :: _).getD 0 false = _
      have hidx : C ⟨0, hi⟩ = C 0 := rfl
      rw [hidx]
      rfl
  | n + 1, C, a, i + 1, hi => by
      have hi' : i < n := by omega
      have ih := litList_getD n (fun j => C j.succ) (fun j => a j.succ) i hi'
      have hspec : C ⟨i + 1, hi⟩ = (fun j : Fin n => C j.succ) ⟨i, hi'⟩ := rfl
      show (headLit C a :: litList (fun j => C j.succ) (fun j => a j.succ)).getD (i + 1) false
        = _
      show (litList (fun j => C j.succ) (fun j => a j.succ)).getD i false = _
      rw [ih]
      have hx : (⟨i, hi'⟩ : Fin n).succ = ⟨i + 1, hi⟩ := rfl
      rw [hx]

/-- `take` un paso más: `anyLt (i+1) = anyLt i || getD i`. -/
theorem any_take_succ : (l : List Bool) → (k : Nat) →
    (l.take (k + 1)).any (fun b => b)
      = ((l.take k).any (fun b => b) || l.getD k false)
  | [], k => by simp
  | a :: t, 0 => by simp
  | a :: t, k + 1 => by
      have ih := any_take_succ t k
      show (((a :: t).take (k + 2)).any (fun b => b)) = _
      rw [List.take_succ_cons, List.take_succ_cons, List.any_cons, List.any_cons]
      have hgd : (a :: t).getD (k + 1) false = t.getD k false := rfl
      rw [hgd, ih, Bool.or_assoc]

theorem anyLt_succ' {n : Nat} (C : Clause n) (a : Assignment n) (i : Nat) :
    anyLt C a (i + 1) = (anyLt C a i || (litList C a).getD i false) :=
  any_take_succ (litList C a) i

/-! ## Invariante del bucle de variables -/

/-- La asignación como palabra de bits. -/
def assignWord {n : Nat} (a : Assignment n) : Word := (List.finRange n).map a

theorem assignWord_getD {n : Nat} (a : Assignment n) {i : Nat} (hi : i < n) :
    (assignWord a).getD i false = a ⟨i, hi⟩ := by
  rw [assignWord, List.getD_eq_getElem?_getD, List.getElem?_map]
  have h : (List.finRange n)[i]? = some ⟨i, hi⟩ := by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi)]
    congr 1
    apply Fin.ext
    simp
  rw [h]
  rfl

theorem assignWord_length {n : Nat} (a : Assignment n) : (assignWord a).length = n := by
  rw [assignWord, List.length_map, List.length_finRange]

/-- Un paso de `varBody` sobre la cláusula `C` en la posición `i`: lee los dos bits del
literal `i` y actualiza `acc` con su verdad. -/
theorem varBody_step_inv (n : Nat) (C : Clause n) (a : Assignment n)
    (pre post : Word) (i : Nat) (hi : i < n) (s : St)
    (hinput : s.input = pre ++ (encClause n C ++ post))
    (hwit : ∀ j (hj : j < n), s.wit.getD j false = a ⟨j, hj⟩)
    (hread : s.read = pre.length + 2 * i)
    (hwread : s.wread = i) :
    (Prog.run varBody s).input = s.input
    ∧ (Prog.run varBody s).wit = s.wit
    ∧ (Prog.run varBody s).read = pre.length + 2 * (i + 1)
    ∧ (Prog.run varBody s).wread = i + 1
    ∧ (Prog.run varBody s).acc = (s.acc || (litList C a).getD i false) := by
  have hbit : ∀ k : Nat, 2 * i + k < 2 * n → s.input.getD (s.read + k) false
      = (encClause n C).getD (2 * i + k) false := by
    intro k hk
    rw [hread, hinput]
    have h1 : pre.length + 2 * i + k = pre.length + (2 * i + k) := by omega
    rw [h1, getD_append_ge _ _ (pre.length + (2 * i + k)) (Nat.le_add_right _ _)]
    have h2 : pre.length + (2 * i + k) - pre.length = 2 * i + k := by omega
    rw [h2, getD_append_lt _ _ (2 * i + k) (by rw [encClause_length]; omega)]
  have hpres := (encClause_getD n C i hi).1
  have hsign := (encClause_getD n C i hi).2
  have hb0' : s.input.getD s.read false = (encClause n C).getD (2 * i) false := by
    have h := hbit 0 (by omega)
    rwa [Nat.add_zero, Nat.add_zero] at h
  have hb1' : s.input.getD (s.read + 1) false = (encClause n C).getD (2 * i + 1) false := hbit 1 (by omega)
  cases hCi : C ⟨i, hi⟩ with
  | none =>
      have hp : (encClause n C).getD (2 * i) false = false := by rw [hpres, hCi]
      have h0 : s.input.getD s.read false = false := by rw [hb0']; exact hp
      rw [varBody_absent h0]
      have hlit : (litList C a).getD i false = false := by
        rw [litList_getD n C a i hi, hCi]
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · show s.read + 2 = pre.length + 2 * (i + 1)
        rw [hread]; omega
      · show s.wread + 1 = i + 1
        rw [hwread]
      · show s.acc = (s.acc || (litList C a).getD i false)
        rw [hlit]
        cases s.acc <;> rfl
  | some sg =>
      have hp : (encClause n C).getD (2 * i) false = true := by rw [hpres, hCi]
      have hs : (encClause n C).getD (2 * i + 1) false = bitOfSign sg := by
        rw [hsign, hCi]
      have h0 : s.input.getD s.read false = true := by rw [hb0']; exact hp
      have h1 : s.input.getD (s.read + 1) false = bitOfSign sg := by rw [hb1']; exact hs
      rw [varBody_present h0 h1]
      have hlit : (litList C a).getD i false = !litFalse sg (a ⟨i, hi⟩) := by
        rw [litList_getD n C a i hi, hCi]
      have hxor : (bitOfSign sg ^^ s.wit.getD s.wread false) = !litFalse sg (a ⟨i, hi⟩) := by
        rw [hwread, hwit i hi]
        cases sg <;> cases a ⟨i, hi⟩ <;> rfl
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · show s.read + 2 = pre.length + 2 * (i + 1)
        rw [hread]; omega
      · show s.wread + 1 = i + 1
        rw [hwread]
      · show (s.acc || (bitOfSign sg ^^ s.wit.getD s.wread false))
          = (s.acc || (litList C a).getD i false)
        rw [hxor, hlit]

/-- **Invariante del bucle de variables**: tras `n` pasos de `varBody` sobre la cláusula
`C` (leída desde `pre.length`), `acc = !clauseFalse C a`. -/
theorem varLoop_acc (n : Nat) (C : Clause n) (a : Assignment n) (pre post : Word)
    (s : St) (hinput : s.input = pre ++ (encClause n C ++ post))
    (hwit : ∀ j (hj : j < n), s.wit.getD j false = a ⟨j, hj⟩)
    (haux : s.aux.length = n)
    (hread0 : s.read = pre.length) (hwread0 : s.wread = 0) (hacc0 : s.acc = false) :
    (Prog.run (Prog.repN Bound.auxLen varBody) s).acc = !clauseFalse C a
    ∧ (Prog.run (Prog.repN Bound.auxLen varBody) s).read = pre.length + 2 * n
    ∧ (Prog.run (Prog.repN Bound.auxLen varBody) s).wread = n
    ∧ (Prog.run (Prog.repN Bound.auxLen varBody) s).input = s.input
    ∧ (Prog.run (Prog.repN Bound.auxLen varBody) s).wit = s.wit := by
  have hkey : ∀ j : Nat, j ≤ n →
      (iter j (Prog.run varBody) s).read = pre.length + 2 * j
      ∧ (iter j (Prog.run varBody) s).wread = j
      ∧ (iter j (Prog.run varBody) s).acc = anyLt C a j
      ∧ (iter j (Prog.run varBody) s).input = s.input
      ∧ (iter j (Prog.run varBody) s).wit = s.wit := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨?_, ?_, ?_, rfl, rfl⟩
        · show s.read = pre.length + 2 * 0
          rw [hread0]; omega
        · show s.wread = 0
          exact hwread0
        · show s.acc = anyLt C a 0
          rw [hacc0]; rfl
    | succ i ih =>
        intro hi_le
        obtain ⟨hr, hw, ha, hin, hwi⟩ := ih (by omega)
        have hstep : iter (i + 1) (Prog.run varBody) s
            = Prog.run varBody (iter i (Prog.run varBody) s) := iter_succ i _ _
        have hi : i < n := by omega
        have hst := varBody_step_inv n C a pre post i hi (iter i (Prog.run varBody) s)
          (by rw [hin, hinput]) (by intro j hj; rw [hwi]; exact hwit j hj) hr hw
        obtain ⟨h1, h2, h3, h4, h5⟩ := hst
        rw [hstep]
        refine ⟨h3, h4, ?_, ?_, ?_⟩
        · rw [h5, ha, anyLt_succ']
        · rw [h1, hin]
        · rw [h2, hwi]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hkey n (Nat.le_refl n)
  show (iter s.aux.length (Prog.run varBody) s).acc = !clauseFalse C a
      ∧ (iter s.aux.length (Prog.run varBody) s).read = pre.length + 2 * n
      ∧ (iter s.aux.length (Prog.run varBody) s).wread = n
      ∧ (iter s.aux.length (Prog.run varBody) s).input = s.input
      ∧ (iter s.aux.length (Prog.run varBody) s).wit = s.wit
  rw [haux]
  refine ⟨?_, h1, h2, h4, h5⟩
  rw [h3, clauseFalse_eq_not_anyLt, Bool.not_not]

/-! ## Especificación de `clauseStep` y del bucle de cláusulas -/

theorem encCNF_length (n : Nat) : (F : CNF n) → (encCNF n F).length = 2 * n * F.length
  | [] => rfl
  | C :: T => by
      show (encClause n C ++ encCNF n T).length = 2 * n * (T.length + 1)
      rw [List.length_append, encClause_length, encCNF_length n T, Nat.mul_add, Nat.mul_one]
      omega

/-- `iter` conserva `out` y `aux` (un paso de `varBody` no los toca). -/
theorem varBody_iter_out (k : Nat) (s : St) :
    (iter k (Prog.run varBody) s).out = s.out := by
  induction k generalizing s with
  | zero => rfl
  | succ i ih =>
      rw [iter_succ, (varBody_preserves (s := iter i (Prog.run varBody) s)).2.2.1]
      exact ih s

theorem varBody_iter_aux (k : Nat) (s : St) :
    (iter k (Prog.run varBody) s).aux = s.aux := by
  induction k generalizing s with
  | zero => rfl
  | succ i ih =>
      rw [iter_succ, (varBody_preserves (s := iter i (Prog.run varBody) s)).2.2.2]
      exact ih s

/-- El `ift` final de `clauseStep`: `out := out && acc`, con el resto del estado intacto. -/
theorem ift_acc (t : St) :
    (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse)) t).out
        = (t.out && t.acc)
    ∧ (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse)) t).read = t.read
    ∧ (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse)) t).acc = t.acc
    ∧ (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse)) t).input = t.input
    ∧ (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse)) t).wit = t.wit
    ∧ (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse)) t).aux = t.aux := by
  obtain ⟨inp, rd, wt, wr, ax, ou, fl, ac⟩ := t
  cases ac <;> simp [Prog.run, Cond.eval, execOp, noop_run]

/-- **Un paso de cláusula**: en el estado con `input = pre ++ encClause C ++ post`,
`aux.length = n` y `read = |pre|`, `clauseStep` deja `out := out && !clauseFalse C a`,
`acc := !clauseFalse C a`, y avanza `read` en `2n`. -/
theorem clauseStep_spec (n : Nat) (C : Clause n) (a : Assignment n) (pre post : Word) (s : St)
    (hinput : s.input = pre ++ (encClause n C ++ post))
    (hwit : ∀ j (hj : j < n), s.wit.getD j false = a ⟨j, hj⟩)
    (haux : s.aux.length = n) (hread : s.read = pre.length) :
    (Prog.run clauseStep s).out = (s.out && !clauseFalse C a)
    ∧ (Prog.run clauseStep s).read = pre.length + 2 * n
    ∧ (Prog.run clauseStep s).acc = !clauseFalse C a
    ∧ (Prog.run clauseStep s).input = s.input
    ∧ (Prog.run clauseStep s).wit = s.wit
    ∧ (Prog.run clauseStep s).aux = s.aux := by
  obtain ⟨hacc, hr, hwr, hin, hwi⟩ := varLoop_acc n C a pre post
    (execOp Op.accFalse (execOp Op.resetW s)) hinput hwit haux
    (by show s.read = pre.length; exact hread) rfl rfl
  have houtloop : (Prog.run (Prog.repN Bound.auxLen varBody)
      (execOp Op.accFalse (execOp Op.resetW s))).out = s.out := by
    rw [show Prog.run (Prog.repN Bound.auxLen varBody)
        (execOp Op.accFalse (execOp Op.resetW s))
      = iter s.aux.length (Prog.run varBody) (execOp Op.accFalse (execOp Op.resetW s)) from rfl]
    rw [varBody_iter_out]
    rfl
  have hauxloop : (Prog.run (Prog.repN Bound.auxLen varBody)
      (execOp Op.accFalse (execOp Op.resetW s))).aux = s.aux := by
    rw [show Prog.run (Prog.repN Bound.auxLen varBody)
        (execOp Op.accFalse (execOp Op.resetW s))
      = iter s.aux.length (Prog.run varBody) (execOp Op.accFalse (execOp Op.resetW s)) from rfl]
    rw [varBody_iter_aux]
    rfl
  obtain ⟨ho, hrd, hac, hinp, hwt, hax⟩ := ift_acc (Prog.run (Prog.repN Bound.auxLen varBody)
    (execOp Op.accFalse (execOp Op.resetW s)))
  show (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse))
      (Prog.run (Prog.repN Bound.auxLen varBody) (execOp Op.accFalse (execOp Op.resetW s)))).out
      = (s.out && !clauseFalse C a)
    ∧ (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse))
      (Prog.run (Prog.repN Bound.auxLen varBody) (execOp Op.accFalse (execOp Op.resetW s)))).read
      = pre.length + 2 * n
    ∧ (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse))
      (Prog.run (Prog.repN Bound.auxLen varBody) (execOp Op.accFalse (execOp Op.resetW s)))).acc
      = !clauseFalse C a
    ∧ (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse))
      (Prog.run (Prog.repN Bound.auxLen varBody) (execOp Op.accFalse (execOp Op.resetW s)))).input
      = s.input
    ∧ (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse))
      (Prog.run (Prog.repN Bound.auxLen varBody) (execOp Op.accFalse (execOp Op.resetW s)))).wit
      = s.wit
    ∧ (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse))
      (Prog.run (Prog.repN Bound.auxLen varBody) (execOp Op.accFalse (execOp Op.resetW s)))).aux
      = s.aux
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho, houtloop, hacc]
  · rw [hrd, hr]
  · rw [hac, hacc]
  · rw [hinp, hin]
    rfl
  · rw [hwt, hwi]
    rfl
  · rw [hax, hauxloop]
/-! ## Invariante del bucle de cláusulas -/

/-- Con la entrada ya consumida, `bodyB` no hace nada. -/
theorem bodyB_noop {s : St} (h : s.input.length ≤ s.read) : Prog.run bodyB s = s := by
  unfold bodyB
  have h1 : (Cond.readEnd).eval s = true := decide_eq_true h
  show (if (Cond.readEnd).eval s then Prog.run noop s else Prog.run clauseStep s) = s
  rw [h1]
  exact noop_run s

theorem iter_bodyB_const (j : Nat) {s : St} (h : s.input.length ≤ s.read) :
    iter j (Prog.run bodyB) s = s := by
  have hf : Prog.run bodyB s = s := bodyB_noop h
  induction j with
  | zero => rfl
  | succ i ih => rw [iter_succ, ih]; exact hf

/-- La iteración se parte: `iter (a+b) = iter b ∘ iter a`. -/
theorem iter_add (a b : Nat) (f : St → St) (s : St) :
    iter (a + b) f s = iter b f (iter a f s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
      rw [Nat.succ_add]
      show iter (k + b) f (f s) = iter b f (iter (k + 1) f s)
      rw [ih (f s)]
      rfl

/-- **Invariante del bucle de cláusulas**: procesar `F` (con `pre` ya leído) deja
`out := out && !falsifies F a`, `read := |pre| + 2n·|F|`, y no toca `input` ni `aux`. -/
theorem phaseB_iter (n : Nat) (hn : 1 ≤ n) (a : Assignment n) :
    (F : CNF n) → ∀ (pre : Word) (s : St),
      s.input = pre ++ encCNF n F →
      (∀ j (hj : j < n), s.wit.getD j false = a ⟨j, hj⟩) →
      s.aux.length = n → s.read = pre.length →
      (iter F.length (Prog.run bodyB) s).out = (s.out && !(falsifies F a))
      ∧ (iter F.length (Prog.run bodyB) s).read = pre.length + 2 * n * F.length
      ∧ (iter F.length (Prog.run bodyB) s).input = s.input
      ∧ (iter F.length (Prog.run bodyB) s).aux = s.aux := by
  intro F
  induction F with
  | nil =>
      intro pre s hinput hwit haux hread
      refine ⟨?_, ?_, rfl, rfl⟩
      · show s.out = (s.out && !(List.any ([] : CNF n) (fun C => clauseFalse C a)))
        rw [List.any_nil]
        cases s.out <;> rfl
      · show s.read = pre.length + 2 * n * ([] : CNF n).length
        rw [List.length_nil, Nat.mul_zero, Nat.add_zero]
        exact hread
  | cons C T ih =>
      intro pre s hinput hwit haux hread
      have hlt : s.read < s.input.length := by
        rw [hinput, hread, encCNF_cons, List.length_append, List.length_append,
          encClause_length, encCNF_length]
        omega
      have hb : Prog.run bodyB s = Prog.run clauseStep s := bodyB_step hlt
      obtain ⟨hout, hrd, hacc, hinp, hwit', haux'⟩ :=
        clauseStep_spec n C a pre (encCNF n T) s
          (by rw [hinput, encCNF_cons]) hwit haux hread
      have hinput2 : (Prog.run clauseStep s).input = (pre ++ encClause n C) ++ encCNF n T := by
        rw [hinp, hinput, encCNF_cons]
        exact (List.append_assoc pre (encClause n C) (encCNF n T)).symm
      have hwit2 : ∀ j (hj : j < n), (Prog.run clauseStep s).wit.getD j false = a ⟨j, hj⟩ := by
        intro j hj
        rw [hwit']
        exact hwit j hj
      have haux2 : (Prog.run clauseStep s).aux.length = n := by
        rw [haux']; exact haux
      have hread2 : (Prog.run clauseStep s).read = (pre ++ encClause n C).length := by
        rw [hrd, List.length_append, encClause_length]
      obtain ⟨ho, hr, hi, ha⟩ := ih (pre ++ encClause n C) (Prog.run clauseStep s) hinput2 hwit2 haux2 hread2
      have hiter : iter (C :: T).length (Prog.run bodyB) s
          = iter T.length (Prog.run bodyB) (Prog.run bodyB s) := rfl
      rw [hiter, hb]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ho, hout]
        have hf : falsifies (C :: T) a = (clauseFalse C a || falsifies T a) := by
          show List.any (C :: T) (fun C => clauseFalse C a) = _
          rw [List.any_cons]
          rfl
        rw [hf, Bool.not_or, Bool.and_assoc]
      · rw [hr, List.length_append, encClause_length, List.length_cons,
          Nat.mul_add, Nat.mul_one]
        omega
      · rw [hi, hinp]
      · rw [ha, haux']

/-! ## Ensamblaje: qué acepta el verificador -/

/-- **Corrección del verificador sobre instancias**: con la instancia `encInst m F` y un
testigo `w`, el verificador acepta sii `F` se satisface con la asignación que dan los
bits de `w`. -/
theorem satVerifier_out (m : Nat) (F : CNF (m + 1)) (w : Word) :
    (Prog.run satVerifier (initSt (encInst m F) w)).out
      = !(falsifies F (fun i : Fin (m + 1) => w.getD i.val false)) := by
  have hlen : m + 2 ≤ (encInst m F).length := by
    rw [encInst_length]
    omega
  obtain ⟨hout1, hread1, haux1, hinput1, hwit1⟩ := headerPhase_spec m F w hlen
  obtain ⟨ho, hr, hi, ha⟩ :=
    phaseB_iter (m + 1) (by omega) (fun i : Fin (m + 1) => w.getD i.val false)
      F (header (m + 1)) (Prog.run headerPhase (initSt (encInst m F) w))
      (by rw [hinput1]; rfl)
      (fun j hj => by rw [hwit1])
      (by rw [haux1]; simp)
      (by rw [hread1, header_length])
  have hphase : Prog.run phaseB (Prog.run headerPhase (initSt (encInst m F) w))
      = iter (encInst m F).length (Prog.run bodyB)
          (Prog.run headerPhase (initSt (encInst m F) w)) := by
    show iter (Prog.run headerPhase (initSt (encInst m F) w)).input.length (Prog.run bodyB) _ = _
    rw [hinput1]
  show (Prog.run phaseB (Prog.run headerPhase (initSt (encInst m F) w))).out = _
  rw [hphase]
  have hlen2 : (encInst m F).length
      = F.length + ((encInst m F).length - F.length) := by
    have hge : F.length ≤ (encInst m F).length := by
      rw [encInst_length, encCNF_length]
      have h1 : 1 * F.length ≤ (2 * (m + 1)) * F.length :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.one_mul] at h1
      omega
    omega
  rw [hlen2, iter_add]
  have hreadF : (iter F.length (Prog.run bodyB)
        (Prog.run headerPhase (initSt (encInst m F) w))).read
      = (iter F.length (Prog.run bodyB)
        (Prog.run headerPhase (initSt (encInst m F) w))).input.length := by
    rw [hr, hi, hinput1, encInst_length, encCNF_length, header_length]
  rw [iter_bodyB_const _ (Nat.le_of_eq hreadF.symm)]
  rw [ho, hout1]
  rfl

/-! ## Cotas de coste del verificador -/

/-- `headerBody` cuesta a lo sumo 5. -/
theorem headerBody_cost_le (s : St) : Prog.cost headerBody s ≤ 5 := by
  unfold headerBody
  show 1 + (if (Cond.outIs true).eval s then Prog.cost noop s
      else Prog.cost (Prog.seq (Prog.act Op.readBitToFlag)
        (Prog.seq (Prog.act Op.next)
          (Prog.ift (Cond.flagIs false) (Prog.act Op.outTrue)
            (Prog.act (Op.push true))))) s) ≤ 5
  split
  · rw [noop_cost]; omega
  · show 1 + (1 + (1 + Prog.cost (Prog.ift (Cond.flagIs false) (Prog.act Op.outTrue) (Prog.act (Op.push true))) _)) ≤ 5
    have hinner : ∀ t : St, Prog.cost (Prog.ift (Cond.flagIs false) (Prog.act Op.outTrue) (Prog.act (Op.push true))) t = 2 := by
      intro t
      show 1 + (if (Cond.flagIs false).eval t then Prog.cost (Prog.act Op.outTrue) t
        else Prog.cost (Prog.act (Op.push true)) t) = 2
      split <;> rfl
    rw [hinner]
    omega

/-- `headerBody` no toca la cinta de trabajo `aux` salvo empujar. -/
theorem headerBody_aux_le (s : St) : (Prog.run headerBody s).aux.length ≤ s.aux.length + 1 := by
  cases hout : s.out with
  | true => simp [headerBody, Prog.run, Cond.eval, hout, noop_run]
  | false =>
      cases hb : s.input[s.read]?.getD false with
      | false => simp [headerBody, Prog.run, Cond.eval, execOp, hout, hb]
      | true => simp [headerBody, Prog.run, Cond.eval, execOp, hout, hb]

/-- `headerBody` no toca `input` ni `wit`. -/
theorem headerBody_preserves (s : St) :
    (Prog.run headerBody s).input = s.input ∧ (Prog.run headerBody s).wit = s.wit := by
  cases hout : s.out with
  | true => simp [headerBody, Prog.run, Cond.eval, hout, noop_run]
  | false =>
      cases hb : s.input[s.read]?.getD false with
      | false => simp [headerBody, Prog.run, Cond.eval, execOp, hout, hb]
      | true => simp [headerBody, Prog.run, Cond.eval, execOp, hout, hb]

theorem iter_aux_le (j : Nat) (s : St) :
    (iter j (Prog.run headerBody) s).aux.length ≤ s.aux.length + j := by
  induction j generalizing s with
  | zero => show s.aux.length <= s.aux.length + 0; omega
  | succ i ih =>
      show (iter i (Prog.run headerBody) (Prog.run headerBody s)).aux.length ≤ s.aux.length + (i + 1)
      have h1 := ih (Prog.run headerBody s)
      have h2 := headerBody_aux_le s
      calc (iter i (Prog.run headerBody) (Prog.run headerBody s)).aux.length ≤ (Prog.run headerBody s).aux.length + i := h1
        _ ≤ (s.aux.length + 1) + i := Nat.add_le_add_right h2 i
        _ = s.aux.length + (i + 1) := by omega

theorem headerPhase_cost_le (s : St) : Prog.cost headerPhase s ≤ 5 * s.input.length := by
  show iterCost s.input.length (Prog.run headerBody) (Prog.cost headerBody) s ≤ _
  have h := iterCost_le s.input.length (Prog.run headerBody) (Prog.cost headerBody) 5
    headerBody_cost_le s
  omega

theorem headerPhase_aux_le (s : St) :
    (Prog.run headerPhase s).aux.length ≤ s.aux.length + s.input.length := by
  show (iter s.input.length (Prog.run headerBody) s).aux.length ≤ _
  exact iter_aux_le s.input.length s

theorem headerPhase_input (s : St) : (Prog.run headerPhase s).input = s.input := by
  have hgen : ∀ j : Nat, (iter j (Prog.run headerBody) s).input = s.input := by
    intro j
    induction j generalizing s with
    | zero => rfl
    | succ i ih =>
        rw [iter_succ, (headerBody_preserves _).1]
        exact ih s
  exact hgen s.input.length
/-- `clauseStep` cuesta a lo sumo `8|aux| + 4`. -/
theorem clauseStep_cost_le (s : St) : Prog.cost clauseStep s ≤ 8 * s.aux.length + 4 := by
  have hloop : Prog.cost (Prog.repN Bound.auxLen varBody)
      (execOp Op.accFalse (execOp Op.resetW s)) ≤ 8 * s.aux.length :=
    varLoop_cost_le s.aux.length _ rfl
  have hif : Prog.cost (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse))
      ((Prog.repN Bound.auxLen varBody).run ((Prog.act Op.accFalse).run ((Prog.act Op.resetW).run s))) ≤ 2 := by
    show 1 + (if (Cond.accIs true).eval _ then Prog.cost noop _ else Prog.cost (Prog.act Op.outFalse) _) ≤ 2
    show 1 + (if (Cond.accIs true).eval _
        then Prog.cost noop _ else Prog.cost (Prog.act Op.outFalse) _) ≤ 2
    split
    · rw [noop_cost]; omega
    · show 1 + 1 ≤ 2; omega
  show 1 + (1 + (Prog.cost (Prog.repN Bound.auxLen varBody)
      (execOp Op.accFalse (execOp Op.resetW s))
      + Prog.cost (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse)) _)) ≤ _
  omega

/-- El `ift` de salida de `clauseStep` no toca `input`. -/
theorem ift_acc_input (t : St) :
    (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse)) t).input = t.input := by
  by_cases h : (Cond.accIs true).eval t = true
  · show (if (Cond.accIs true).eval t then Prog.run noop t
        else Prog.run (Prog.act Op.outFalse) t).input = t.input
    rw [if_pos h, noop_run]
  · have h' : (Cond.accIs true).eval t = false := by
      cases hh : (Cond.accIs true).eval t <;> simp_all
    show (if (Cond.accIs true).eval t then Prog.run noop t
        else Prog.run (Prog.act Op.outFalse) t).input = t.input
    rw [if_neg (by simp [h'])]
    rfl

/-- El `ift` de salida de `clauseStep` no toca `aux`. -/
theorem ift_acc_aux (t : St) :
    (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse)) t).aux = t.aux := by
  by_cases h : (Cond.accIs true).eval t = true
  · show (if (Cond.accIs true).eval t then Prog.run noop t
        else Prog.run (Prog.act Op.outFalse) t).aux = t.aux
    rw [if_pos h, noop_run]
  · have h' : (Cond.accIs true).eval t = false := by
      cases hh : (Cond.accIs true).eval t <;> simp_all
    show (if (Cond.accIs true).eval t then Prog.run noop t
        else Prog.run (Prog.act Op.outFalse) t).aux = t.aux
    rw [if_neg (by simp [h'])]
    rfl

theorem varBody_iter_input (j : Nat) (t : St) :
    (iter j (Prog.run varBody) t).input = t.input := by
  induction j generalizing t with
  | zero => rfl
  | succ i ih =>
      show (iter i (Prog.run varBody) (Prog.run varBody t)).input = t.input
      rw [ih (Prog.run varBody t), (varBody_preserves (s := t)).1]

theorem varBody_iter_aux_eq (j : Nat) (t : St) :
    (iter j (Prog.run varBody) t).aux = t.aux := by
  induction j generalizing t with
  | zero => rfl
  | succ i ih =>
      show (iter i (Prog.run varBody) (Prog.run varBody t)).aux = t.aux
      rw [ih (Prog.run varBody t), (varBody_preserves (s := t)).2.2.2]

theorem clauseStep_input (s : St) : (Prog.run clauseStep s).input = s.input := by
  show (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse))
      (iter (execOp Op.accFalse (execOp Op.resetW s)).aux.length
        (Prog.run varBody) (execOp Op.accFalse (execOp Op.resetW s)))).input = s.input
  rw [ift_acc_input, varBody_iter_input]
  rfl

theorem clauseStep_aux (s : St) : (Prog.run clauseStep s).aux = s.aux := by
  show (Prog.run (Prog.ift (Cond.accIs true) noop (Prog.act Op.outFalse))
      (iter (execOp Op.accFalse (execOp Op.resetW s)).aux.length
        (Prog.run varBody) (execOp Op.accFalse (execOp Op.resetW s)))).aux = s.aux
  rw [ift_acc_aux, varBody_iter_aux_eq]
  rfl

/-- `bodyB` cuesta a lo sumo `8|input| + 5` cuando `|aux| ≤ |input|`. -/
theorem bodyB_cost_le (s : St) (h : s.aux.length ≤ s.input.length) :
    Prog.cost bodyB s ≤ 8 * s.input.length + 5 := by
  show 1 + (if (Cond.readEnd).eval s then Prog.cost noop s else Prog.cost clauseStep s) ≤ _
  split
  · rw [noop_cost]; omega
  · have := clauseStep_cost_le s; omega

theorem bodyB_input (s : St) : (Prog.run bodyB s).input = s.input := by
  show (if (Cond.readEnd).eval s then Prog.run noop s else Prog.run clauseStep s).input = _
  split
  · rw [noop_run]
  · rw [clauseStep_input]

theorem bodyB_aux (s : St) : (Prog.run bodyB s).aux = s.aux := by
  show (if (Cond.readEnd).eval s then Prog.run noop s else Prog.run clauseStep s).aux = _
  split
  · rw [noop_run]
  · rw [clauseStep_aux]

/-- Coste de `j` iteraciones de `bodyB` desde un estado con `|aux| ≤ |input|`. -/
theorem iter_bodyB_cost (j : Nat) (s : St) (h : s.aux.length ≤ s.input.length) :
    iterCost j (Prog.run bodyB) (Prog.cost bodyB) s
      ≤ j * (8 * s.input.length + 5) := by
  induction j generalizing s with
  | zero => exact Nat.zero_le _
  | succ i ih =>
      show Prog.cost bodyB s + iterCost i (Prog.run bodyB) (Prog.cost bodyB)
          (Prog.run bodyB s) ≤ (i + 1) * (8 * s.input.length + 5)
      have hin : (Prog.run bodyB s).input = s.input := bodyB_input s
      have hax : (Prog.run bodyB s).aux = s.aux := bodyB_aux s
      have hc : Prog.cost bodyB s ≤ 8 * s.input.length + 5 := bodyB_cost_le s h
      have h' : (Prog.run bodyB s).aux.length ≤ (Prog.run bodyB s).input.length := by
        rw [hin, hax]; exact h
      have hih := ih (Prog.run bodyB s) h'
      rw [hin] at hih
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Cota de coste del verificador** (independiente del testigo). -/
theorem satVerifier_cost_le (x w : Word) :
    Prog.cost satVerifier (initSt x w) ≤ 8 * (x.length * x.length) + 10 * x.length := by
  -- fase A
  have hA : Prog.cost headerPhase (initSt x w) ≤ 5 * x.length := headerPhase_cost_le _
  -- estado tras la fase A
  have hauxA : (Prog.run headerPhase (initSt x w)).aux.length ≤ x.length := by
    have h := headerPhase_aux_le (initSt x w)
    simp only [initSt, List.length_nil, Nat.zero_add] at h
    exact h
  have hinA : (Prog.run headerPhase (initSt x w)).input = x := by
    rw [headerPhase_input]; rfl
  -- fase B
  have hB : Prog.cost phaseB (Prog.run headerPhase (initSt x w))
      ≤ x.length * (8 * x.length + 5) := by
    show iterCost (Prog.run headerPhase (initSt x w)).input.length
      (Prog.run bodyB) (Prog.cost bodyB) _ ≤ _
    rw [hinA]
    have h := iter_bodyB_cost x.length (Prog.run headerPhase (initSt x w)) (by rw [hinA]; exact hauxA)
    rw [hinA] at h
    exact h
  show Prog.cost headerPhase (initSt x w)
      + Prog.cost phaseB (Prog.run headerPhase (initSt x w)) ≤ _
  have hexp : x.length * (8 * x.length + 5) = 8 * (x.length * x.length) + 5 * x.length := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm x.length 5]
  rw [hexp] at hB
  have hsum := Nat.add_le_add hA hB
  omega
/-! ## `SAT ∈ NP` -/

/-- Cota polinómica del verificador: `8n² + 10n + 9`. -/
def satCostBound (n : Nat) : Nat := 8 * (n * n) + 10 * n + 9

theorem satCostBound_mono : Monotone satCostBound := by
  intro n m h
  show 8 * (n * n) + 10 * n + 9 ≤ 8 * (m * m) + 10 * m + 9
  have h1 : n * n ≤ m * m := Nat.mul_le_mul h h
  have h2 : 8 * (n * n) ≤ 8 * (m * m) := Nat.mul_le_mul_left 8 h1
  have h3 : 10 * n ≤ 10 * m := Nat.mul_le_mul_left 10 h
  omega

/-- El lenguaje que acepta el verificador: instancias para las que existe un testigo de
longitud acotada que hace aceptar al verificador. -/
def verLang (x : Word) : Prop :=
  ∃ w : Word, (Prog.run satVerifier (initSt x w)).out = true ∧ w.length ≤ satCostBound x.length

/-- **`SAT ∈ NP`** (forma del verificador): el lenguaje aceptado por `satVerifier` con
testigo de longitud polinómica está en `NP`. -/
theorem verLang_inNP : InNP verLang := by
  refine ⟨satVerifier, satCostBound, satCostBound, satCostBound_mono, satCostBound_mono,
    ?_, ?_⟩
  · intro x
    exact Iff.rfl
  · intro x w
    have h1 : Prog.cost satVerifier (initSt x w)
        ≤ 8 * (x.length * x.length) + 10 * x.length := satVerifier_cost_le x w
    have h2 : 8 * (x.length * x.length) + 10 * x.length + 9
        ≤ satCostBound (x.length + w.length) := by
      show 8 * (x.length * x.length) + 10 * x.length + 9
        ≤ 8 * ((x.length + w.length) * (x.length + w.length)) + 10 * (x.length + w.length) + 9
      have hm := satCostBound_mono x.length (x.length + w.length) (Nat.le_add_right _ _)
      show 8 * (x.length * x.length) + 10 * x.length + 9 ≤ satCostBound (x.length + w.length)
      exact hm
    show Prog.cost satVerifier (initSt x w) ≤ satCostBound (x.length + w.length)
    omega

/-- **El verificador decide SAT sobre las instancias bien formadas**: para `encInst m F`
(y cualquier testigo `w`), acepta sii `F` se satisface con los bits de `w`. -/
theorem satVerifier_inst (m : Nat) (F : CNF (m + 1)) (w : Word) :
    (Prog.run satVerifier (initSt (encInst m F) w)).out = true
      ↔ ∃ a : Assignment (m + 1), (∀ i : Fin (m + 1), a i = w.getD i.val false)
          ∧ falsifies F a = false := by
  rw [satVerifier_out]
  constructor
  · intro h
    refine ⟨fun i => w.getD i.val false, fun _ => rfl, ?_⟩
    -- `!(falsifies F a) = true` → `falsifies F a = false`
    cases hf : falsifies F (fun i : Fin (m + 1) => w.getD i.val false) with
    | false => rfl
    | true => rw [hf] at h; exact Bool.noConfusion h
  · rintro ⟨a, ha, hf⟩
    have ha' : (fun i : Fin (m + 1) => w.getD i.val false) = a := by
      funext i
      exact (ha i).symm
    rw [ha', hf]
    rfl

/-- **Consecuencia**: `encInst m F` es aceptada por el verificador (con algún testigo) sii
`F` es satisfacible. -/
theorem satVerifier_inst_sat (m : Nat) (F : CNF (m + 1)) :
    (∃ w : Word, (Prog.run satVerifier (initSt (encInst m F) w)).out = true)
      ↔ ∃ a : Assignment (m + 1), falsifies F a = false := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, _, hfa⟩ := (satVerifier_inst m F w).mp hw
    exact ⟨a, hfa⟩
  · rintro ⟨a, hfa⟩
    refine ⟨assignWord a, ?_⟩
    rw [satVerifier_inst]
    refine ⟨a, fun i => ?_, hfa⟩
    rw [assignWord_getD a i.isLt]

end Riveros.Cx
