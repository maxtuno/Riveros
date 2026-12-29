import Riveros.ComplexityClosure

/-!
# F14 — `P` es cerrado por intersección y unión (con la disciplina sin `swapInAux`)

La ronda 21 documentó una **obstrucción de modelo**: la única operación de
`Complexity.lean` que modifica `input` es `Op.swapInAux` (`input ↔ aux`), así que un
decisor `p` puede destruir la entrada y el decisor `q` ya no puede releer `x`; la
composición natural de dos decisores no cerraba `P ∩` ni `P ∪`.

La nota de la ronda 21 dejaba tres desenlaces y señalaba el tercero como el más limpio
—no toca `St` ni `Op`—: una **disciplina sintáctica** sobre `Prog`. Es la que se
implementa aquí.

- `Prog.noSwap`: el programa no usa `Op.swapInAux` en ningún nodo.
- **`run_input_of_noSwap`**: un programa sin `swapInAux` **conserva la entrada**
  (`(Prog.run p s).input = s.input`), por inducción estructural (iteración incluida).
- `InP_safe L`: la clase `P` restringida a decisores con la disciplina.
- **`InP_safe_inter`**, **`InP_safe_union`**: `InP_safe` es cerrado por intersección y
  unión. El programa compuesto corre el primer decisor y, según su salida, o devuelve
  `false`/`true` o corre el segundo desde el estado limpio (`cleanKeepWit`), lo que es
  legítimo porque la entrada sigue siendo `x` (disciplina) y `DecidesInTime` cuantifica
  sobre cualquier cinta de trabajo.
- **`InP_inter`**, **`InP_union`**, **`InP_compl_safe`**: las versiones para `InP`.
- **`containsTrue_inP_safe`**: la disciplina no es vacua (`containsTrue` no usa
  `swapInAux`), y `containsTrue_inter_inP` la instancia.

Lo que **no** se afirma: que `P` sea cerrado por `∩`/`∪` sin la disciplina. Ésa es
exactamente la obstrucción: con `swapInAux` permitido en un decisor arbitrario el modelo
no puede restaurar `input`. La forma incondicional se obtendría restringiendo los
decisores a `InP_safe`, o añadiendo al modelo una operación de restauración
(`aux → input` sin borrar `aux`).

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib) para los enunciados escritos;
[MODELO] para `InP_safe` como versión disciplinada de `P`.
-/

namespace Riveros.Cx

/-! ## La disciplina: programas que no intercambian entrada y pila -/

/-- `p.noSwap`: el programa no usa `Op.swapInAux`. -/
def Prog.noSwap : Prog → Prop
  | Prog.act o => o ≠ Op.swapInAux
  | Prog.seq p q => p.noSwap ∧ q.noSwap
  | Prog.ift _ p q => p.noSwap ∧ q.noSwap
  | Prog.rep _ p => p.noSwap
  | Prog.repN _ p => p.noSwap

theorem noSwap_seq {p q : Prog} (hp : p.noSwap) (hq : q.noSwap) :
    (Prog.seq p q).noSwap := ⟨hp, hq⟩

theorem noSwap_ift {c : Cond} {p q : Prog} (hp : p.noSwap) (hq : q.noSwap) :
    (Prog.ift c p q).noSwap := ⟨hp, hq⟩

/-- `cleanKeepWit` no usa `swapInAux`. -/
theorem cleanKeepWit_noSwap : cleanKeepWit.noSwap := by
  simp [cleanKeepWit, Prog.noSwap]

/-- La iteración de una función que conserva la entrada la conserva. -/
theorem iter_input (n : Nat) (f : St → St) (hf : ∀ s, (f s).input = s.input) (s : St) :
    (iter n f s).input = s.input := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
      show (iter k f (f s)).input = s.input
      rw [ih (f s), hf s]

/-- **Un programa sin `swapInAux` conserva la entrada.** -/
theorem run_input_of_noSwap : (p : Prog) → p.noSwap → ∀ s : St,
    (Prog.run p s).input = s.input
  | Prog.act o, h, s => by
      cases o with
      | swapInAux => exact absurd rfl h
      | _ => rfl
  | Prog.seq p q, h, s => by
      show (Prog.run q (Prog.run p s)).input = s.input
      rw [run_input_of_noSwap q h.2, run_input_of_noSwap p h.1]
  | Prog.ift c p q, h, s => by
      show (if c.eval s then Prog.run p s else Prog.run q s).input = s.input
      split
      · exact run_input_of_noSwap p h.1 s
      · exact run_input_of_noSwap q h.2 s
  | Prog.rep n p, h, s => by
      show (iter n p.run s).input = s.input
      exact iter_input n p.run (fun t => run_input_of_noSwap p h t) s
  | Prog.repN b p, h, s => by
      show (iter (Bound.val b s) p.run s).input = s.input
      exact iter_input (Bound.val b s) p.run (fun t => run_input_of_noSwap p h t) s

/-! ## Combinadores de decisores -/

/-- Conjunción: se ejecuta `p`; si acepta, se ejecuta `q` desde el estado limpio (la
entrada se conserva por `noSwap`); si no, se devuelve `false`. -/
def andProg (p q : Prog) : Prog :=
  Prog.seq p
    (Prog.ift (Cond.outIs true)
      (Prog.seq cleanKeepWit q)
      (Prog.act Op.outFalse))

/-- Disyunción: se ejecuta `p`; si acepta, se devuelve `true`; si no, se ejecuta `q` desde
el estado limpio. -/
def orProg (p q : Prog) : Prog :=
  Prog.seq p
    (Prog.ift (Cond.outIs true)
      (Prog.act Op.outTrue)
      (Prog.seq cleanKeepWit q))

theorem andProg_noSwap {p q : Prog} (hp : p.noSwap) (hq : q.noSwap) :
    (andProg p q).noSwap := by
  refine noSwap_seq hp ?_
  exact noSwap_ift ⟨cleanKeepWit_noSwap, hq⟩ (by
    intro h
    exact Op.noConfusion h)

theorem orProg_noSwap {p q : Prog} (hp : p.noSwap) (hq : q.noSwap) :
    (orProg p q).noSwap := by
  refine noSwap_seq hp ?_
  exact noSwap_ift (by intro h; exact Op.noConfusion h) ⟨cleanKeepWit_noSwap, hq⟩

/-! ## Ecuaciones de los combinadores -/

theorem run_andProg_acepta {p q : Prog} {x w : Word}
    (hpv : (Prog.run p (initSt x w)).out = true)
    (hpres : (Prog.run p (initSt x w)).input = x) :
    Prog.run (andProg p q) (initSt x w)
      = Prog.run q (initSt x (Prog.run p (initSt x w)).wit) := by
  simp [andProg, Prog.run, Cond.eval, hpv, cleanKeepWit_run, hpres]

theorem out_andProg_rechaza {p q : Prog} {x w : Word}
    (hpv : (Prog.run p (initSt x w)).out = false) :
    (Prog.run (andProg p q) (initSt x w)).out = false := by
  simp [andProg, Prog.run, Cond.eval, execOp, hpv]

theorem cost_andProg_acepta {p q : Prog} {x w : Word}
    (hpv : (Prog.run p (initSt x w)).out = true) :
    Prog.cost (andProg p q) (initSt x w)
      = Prog.cost p (initSt x w)
        + (1 + (6 + Prog.cost q (Prog.run cleanKeepWit (Prog.run p (initSt x w))))) := by
  simp [andProg, Prog.cost, Cond.eval, hpv, cleanKeepWit_cost]

theorem cost_andProg_rechaza {p q : Prog} {x w : Word}
    (hpv : (Prog.run p (initSt x w)).out = false) :
    Prog.cost (andProg p q) (initSt x w)
      = Prog.cost p (initSt x w) + 2 := by
  simp [andProg, Prog.cost, Cond.eval, hpv]

theorem out_orProg_acepta {p q : Prog} {x w : Word}
    (hpv : (Prog.run p (initSt x w)).out = true) :
    (Prog.run (orProg p q) (initSt x w)).out = true := by
  simp [orProg, Prog.run, Cond.eval, execOp, hpv]

theorem run_orProg_rechaza {p q : Prog} {x w : Word}
    (hpv : (Prog.run p (initSt x w)).out = false)
    (hpres : (Prog.run p (initSt x w)).input = x) :
    Prog.run (orProg p q) (initSt x w)
      = Prog.run q (initSt x (Prog.run p (initSt x w)).wit) := by
  simp [orProg, Prog.run, Cond.eval, hpv, cleanKeepWit_run, hpres]

theorem cost_orProg_acepta {p q : Prog} {x w : Word}
    (hpv : (Prog.run p (initSt x w)).out = true) :
    Prog.cost (orProg p q) (initSt x w) = Prog.cost p (initSt x w) + 2 := by
  simp [orProg, Prog.cost, Cond.eval, hpv]

theorem cost_orProg_rechaza {p q : Prog} {x w : Word}
    (hpv : (Prog.run p (initSt x w)).out = false) :
    Prog.cost (orProg p q) (initSt x w)
      = Prog.cost p (initSt x w)
        + (1 + (6 + Prog.cost q (Prog.run cleanKeepWit (Prog.run p (initSt x w))))) := by
  simp [orProg, Prog.cost, Cond.eval, hpv, cleanKeepWit_cost]

/-! ## La clase `InP_safe` -/

/-- `P` con la disciplina: hay un decisor **sin `swapInAux`** que decide `L` en tiempo `b`. -/
def InP_safe (L : Word → Prop) : Prop :=
  ∃ (p : Prog) (b : Nat → Nat), Monotone b ∧ p.noSwap ∧ DecidesInTime p L b

/-- Toda la disciplina es `InP`. -/
theorem InP_safe.toInP {L : Word → Prop} (h : InP_safe L) : InP L := by
  obtain ⟨p, b, hb, _, hp⟩ := h
  exact ⟨p, b, hb, hp⟩

/-- La entrada se conserva: `(run p (initSt x w)).input = x` para `p.noSwap`. -/
theorem input_run_noSwap {p : Prog} (h : p.noSwap) (x w : Word) :
    (Prog.run p (initSt x w)).input = x := by
  have h1 := run_input_of_noSwap p h (initSt x w)
  rw [h1]
  rfl

/-! ## Intersección y unión -/

/-- **`InP_safe` cerrado por intersección.** -/
theorem InP_safe_inter {L M : Word → Prop} (hL : InP_safe L) (hM : InP_safe M) :
    InP_safe (fun x => L x ∧ M x) := by
  obtain ⟨p, b, hb, hpn, hp⟩ := hL
  obtain ⟨q, bc, hbc, hqn, hq⟩ := hM
  refine ⟨andProg p q, fun n => b n + bc n + 8, ?_, andProg_noSwap hpn hqn, ?_⟩
  · intro n m hnm
    show b n + bc n + 8 ≤ b m + bc m + 8
    have h1 : b n ≤ b m := hb n m hnm
    have h2 : bc n ≤ bc m := hbc n m hnm
    omega
  · intro x w
    have hpres : (Prog.run p (initSt x w)).input = x := input_run_noSwap hpn x w
    refine ⟨?_, ?_⟩
    · cases hpv : (Prog.run p (initSt x w)).out with
      | true =>
          rw [run_andProg_acepta hpv hpres]
          have hLx : L x := (hp x w).1.mp hpv
          rw [(hq x (Prog.run p (initSt x w)).wit).1]
          exact ⟨fun hMx => ⟨hLx, hMx⟩, fun h => h.2⟩
      | false =>
          rw [out_andProg_rechaza hpv]
          have hLx : ¬ L x := by
            intro hLx
            have : (Prog.run p (initSt x w)).out = true := (hp x w).1.mpr hLx
            rw [hpv] at this
            exact Bool.noConfusion this
          constructor
          · intro hfalse
            exact absurd hfalse (by decide)
          · rintro ⟨hL, -⟩
            exact absurd hL hLx
    · cases hpv : (Prog.run p (initSt x w)).out with
      | true =>
          rw [cost_andProg_acepta hpv, cleanKeepWit_run, hpres]
          have h1 : Prog.cost p (initSt x w) ≤ b x.length := (hp x w).2
          have h2 : Prog.cost q (initSt x (Prog.run p (initSt x w)).wit) ≤ bc x.length :=
            (hq x (Prog.run p (initSt x w)).wit).2
          dsimp only
          omega
      | false =>
          rw [cost_andProg_rechaza hpv]
          have h1 : Prog.cost p (initSt x w) ≤ b x.length := (hp x w).2
          dsimp only
          omega

/-- **`InP_safe` cerrado por unión.** -/
theorem InP_safe_union {L M : Word → Prop} (hL : InP_safe L) (hM : InP_safe M) :
    InP_safe (fun x => L x ∨ M x) := by
  obtain ⟨p, b, hb, hpn, hp⟩ := hL
  obtain ⟨q, bc, hbc, hqn, hq⟩ := hM
  refine ⟨orProg p q, fun n => b n + bc n + 8, ?_, orProg_noSwap hpn hqn, ?_⟩
  · intro n m hnm
    show b n + bc n + 8 ≤ b m + bc m + 8
    have h1 : b n ≤ b m := hb n m hnm
    have h2 : bc n ≤ bc m := hbc n m hnm
    omega
  · intro x w
    have hpres : (Prog.run p (initSt x w)).input = x := input_run_noSwap hpn x w
    refine ⟨?_, ?_⟩
    · cases hpv : (Prog.run p (initSt x w)).out with
      | true =>
          have hLx : L x := (hp x w).1.mp hpv
          rw [out_orProg_acepta hpv]
          simp [hLx]
      | false =>
          rw [run_orProg_rechaza hpv hpres]
          have hLx : ¬ L x := by
            intro hLx
            have : (Prog.run p (initSt x w)).out = true := (hp x w).1.mpr hLx
            rw [hpv] at this
            exact Bool.noConfusion this
          rw [(hq x (Prog.run p (initSt x w)).wit).1]
          constructor
          · intro hMx
            exact Or.inr hMx
          · rintro (hL | hM)
            · exact absurd hL hLx
            · exact hM
    · cases hpv : (Prog.run p (initSt x w)).out with
      | true =>
          rw [cost_orProg_acepta hpv]
          have h1 : Prog.cost p (initSt x w) ≤ b x.length := (hp x w).2
          dsimp only
          omega
      | false =>
          rw [cost_orProg_rechaza hpv, cleanKeepWit_run, hpres]
          have h1 : Prog.cost p (initSt x w) ≤ b x.length := (hp x w).2
          have h2 : Prog.cost q (initSt x (Prog.run p (initSt x w)).wit) ≤ bc x.length :=
            (hq x (Prog.run p (initSt x w)).wit).2
          dsimp only
          omega

/-- **`InP_safe` cerrado por complemento**: se invierte la salida. -/
theorem InP_safe_compl {L : Word → Prop} (h : InP_safe L) :
    InP_safe (fun x => ¬ L x) := by
  obtain ⟨p, b, hb, hpn, hp⟩ := h
  refine ⟨Prog.seq p (Prog.act Op.flipOut), fun n => b n + 1, hb.add_const (c := 1),
    noSwap_seq hpn (by intro h'; exact Op.noConfusion h'), ?_⟩
  intro x w
  refine ⟨?_, ?_⟩
  · show (!((Prog.run p (initSt x w)).out)) = true ↔ ¬ L x
    constructor
    · intro hb' hLx
      have h1 : (Prog.run p (initSt x w)).out = true := (hp x w).1.mpr hLx
      rw [h1] at hb'
      exact Bool.noConfusion hb'
    · intro hnot
      cases h : (Prog.run p (initSt x w)).out with
      | true => exact absurd ((hp x w).1.mp h) hnot
      | false => rfl
  · show Prog.cost p (initSt x w) + 1 ≤ b x.length + 1
    have := (hp x w).2
    omega

/-! ## Las versiones para `InP` -/

/-- **`P` cerrado por intersección** (decisores sin `swapInAux`). -/
theorem InP_inter {L M : Word → Prop} (hL : InP_safe L) (hM : InP_safe M) :
    InP (fun x => L x ∧ M x) :=
  (InP_safe_inter hL hM).toInP

/-- **`P` cerrado por unión** (decisores sin `swapInAux`). -/
theorem InP_union {L M : Word → Prop} (hL : InP_safe L) (hM : InP_safe M) :
    InP (fun x => L x ∨ M x) :=
  (InP_safe_union hL hM).toInP

/-- **`P` cerrado por complemento** (decisores sin `swapInAux`). -/
theorem InP_compl_safe {L : Word → Prop} (h : InP_safe L) : InP (fun x => ¬ L x) :=
  (InP_safe_compl h).toInP

/-! ## La disciplina no es vacua -/

/-- `containsTrue` no usa `swapInAux`. -/
theorem containsTrue_noSwap : containsTrue.noSwap := by
  unfold containsTrue
  intro h
  exact Op.noConfusion h

/-- El lenguaje de `containsTrue` está en `InP_safe`. -/
theorem containsTrue_inP_safe :
    InP_safe (fun x => ∃ i, i < x.length ∧ x.getD i false = true) :=
  ⟨containsTrue, fun n => n, fun _ _ h => h, containsTrue_noSwap, containsTrue_decides⟩

/-- Instancia: la intersección del lenguaje de `containsTrue` consigo mismo está en `P`. -/
theorem containsTrue_inter_inP :
    InP (fun x : Word => (∃ i, i < x.length ∧ x.getD i false = true)
      ∧ (∃ i, i < x.length ∧ x.getD i false = true)) :=
  InP_inter containsTrue_inP_safe containsTrue_inP_safe

/-- Instancia: la unión de `containsTrue` con su complemento está en `P`. -/
theorem containsTrue_union_compl_inP :
    InP (fun x : Word => (∃ i, i < x.length ∧ x.getD i false = true)
      ∨ ¬ (∃ i, i < x.length ∧ x.getD i false = true)) :=
  InP_union containsTrue_inP_safe (InP_safe_compl containsTrue_inP_safe)

end Riveros.Cx
