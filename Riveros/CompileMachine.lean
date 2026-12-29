import Riveros.Machine

/-!
# P14.4 (etapa 2) — Compilación de `Prog` a código plano con `pc` y pila de contadores

La etapa 1 (`Machine.lean`) hizo explícito el control como pila de marcos `Frame`, que
contiene valores de tipo `Prog` (un árbol). Para el tableau de Cook–Levin el control debe
ser **datos**: números. Aquí se compila cada `Prog` a un bloque de instrucciones con
direcciones absolutas:

- `doOp o`: ejecuta `o`, `pc := pc+1`, coste 1.
- `br c e`: si `c.eval s` entonces `pc := pc+1` si no `pc := e`, coste 1.
- `jmp t`: `pc := t`, coste 0.
- `enter k e`: si `k = 0` entonces `pc := e`; si no apila `k` y `pc := pc+1`, coste 0.
- `enterB b e`: igual con `k = boundVal b s` (la cota se lee **al entrar**).
- `loopStep e bp`: mira la cima de la pila de contadores: si `c ≤ 1` la desapila y salta a
  `e`; si no la decrementa y salta al cuerpo `bp`. Coste 0.

El programa `p` se compila a `cblock p a : Nat → Instr` (bloque en la dirección `a`, de
longitud `clen p`), con **direcciones absolutas**: la posición del bloque no cambia su
comportamiento interno.

Resultados principales:

- **`flat_exec`**: si `L0 s + 2 · Prog.cost p s ≤ L`, el bloque `cblock p a` lleva de
  `(pc = a, cs)` a `(pc = a + clen p, cs)` con estado `Prog.run p s`, en a lo sumo
  `ibound p L` pasos.
- **`flat_all`**: `FlatExec p ∧ FlatLoop p` (bucle: con contador `k ≥ 1` en la pila se
  ejecuta `iter k (Prog.run p)` en a lo sumo `k · (ibound p L + 1)` pasos).
- `ReachI_lift`: el alcance sólo depende de las instrucciones del rango ejecutado;
  `ReachI_weaken`: se puede ampliar el rango.
- `ibound` es lineal en `L` y en los literales del programa: cota de pasos **polinómica**.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## Instrucciones y transición -/

/-- Instrucción del código plano. -/
inductive Instr where
  | doOp (o : Op)
  | br (c : Cond) (elsePc : Nat)
  | jmp (t : Nat)
  | enter (k : Nat) (exit : Nat)
  | enterB (b : Bound) (exit : Nat)
  | loopStep (exit : Nat) (bodyPc : Nat)

/-- Transición de una instrucción: nueva configuración de control y estado, con coste. -/
def istepI (i : Instr) (pc : Nat) (cs : List Nat) (s : St) : (Nat × List Nat) × St × Nat :=
  match i with
  | Instr.doOp o => ((pc + 1, cs), execOp o s, 1)
  | Instr.br c e => ((if c.eval s then pc + 1 else e, cs), s, 1)
  | Instr.jmp t => ((t, cs), s, 0)
  | Instr.enter k e => ((if k = 0 then e else pc + 1, if k = 0 then cs else k :: cs), s, 0)
  | Instr.enterB b e =>
      let k := Bound.val b s
      ((if k = 0 then e else pc + 1, if k = 0 then cs else k :: cs), s, 0)
  | Instr.loopStep e bp =>
      (match cs with
       | [] => (e, [])
       | c :: rest => (if c ≤ 1 then (e, rest) else (bp, (c - 1) :: rest)), s, 0)

/-- Un paso de la máquina plana: lee la instrucción en `pc`. -/
def istep (code : Nat → Instr) (pc : Nat) (cs : List Nat) (s : St) :
    (Nat × List Nat) × St × Nat :=
  istepI (code pc) pc cs s

theorem istep_congr {code1 code2 : Nat → Instr} {pc : Nat} {cs : List Nat} {s : St}
    (h : code1 pc = code2 pc) : istep code1 pc cs s = istep code2 pc cs s := by
  simp only [istep, h]

/-! ## Alcanzabilidad en un bloque -/

/-- `ReachI code lo hi n c s c' s'`: en `n` pasos, ejecutando sólo instrucciones de `code`
en direcciones `[lo, hi)`, se pasa de `c, s` a `c', s'`. -/
inductive ReachI (code : Nat → Instr) (lo hi : Nat) :
    Nat → (Nat × List Nat) → St → (Nat × List Nat) → St → Prop
  | zero (c : Nat × List Nat) (s : St) : ReachI code lo hi 0 c s c s
  | step {pc : Nat} {cs : List Nat} {s : St} {n : Nat}
      {pc' : Nat} {cs' : List Nat} {s' : St}
      {pc1 : Nat} {cs1 : List Nat} {s1 : St} {c1 : Nat} :
      lo ≤ pc → pc < hi → istep code pc cs s = ((pc1, cs1), s1, c1) →
      lo ≤ pc1 → pc1 ≤ hi →
      ReachI code lo hi n (pc1, cs1) s1 (pc', cs') s' →
      ReachI code lo hi (n + 1) (pc, cs) s (pc', cs') s'

theorem ReachI.trans {code : Nat → Instr} {lo hi : Nat}
    {n₁ : Nat} {c₁ : Nat × List Nat} {s₁ : St} {c₂ : Nat × List Nat} {s₂ : St}
    {n₂ : Nat} {c₃ : Nat × List Nat} {s₃ : St}
    (h1 : ReachI code lo hi n₁ c₁ s₁ c₂ s₂) (h2 : ReachI code lo hi n₂ c₂ s₂ c₃ s₃) :
    ReachI code lo hi (n₁ + n₂) c₁ s₁ c₃ s₃ := by
  induction h1 with
  | zero =>
      rw [Nat.zero_add]
      exact h2
  | step hlo hlt histep hlo1 hle1 hrest ih =>
      rw [Nat.add_right_comm]
      exact ReachI.step hlo hlt histep hlo1 hle1 (ih h2)

/-- Se puede ampliar el rango de direcciones permitidas. -/
theorem ReachI_weaken {code : Nat → Instr} {lo1 hi1 lo2 hi2 : Nat}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    {n : Nat} {c1 : Nat × List Nat} {s1 : St} {c2 : Nat × List Nat} {s2 : St}
    (h : ReachI code lo1 hi1 n c1 s1 c2 s2) : ReachI code lo2 hi2 n c1 s1 c2 s2 := by
  induction h with
  | zero => exact ReachI.zero _ _
  | step hhlo hhlt histep hhlo1 hhle1 hrest ih =>
      refine ReachI.step ?_ ?_ histep ?_ ?_ ih
      · exact Nat.le_trans hlo hhlo
      · exact Nat.lt_of_lt_of_le hhlt hhi
      · exact Nat.le_trans hlo hhlo1
      · exact Nat.le_trans hhle1 hhi

/-- El alcance sólo depende de las instrucciones del rango ejecutado. -/
theorem ReachI_lift {code1 code2 : Nat → Instr} {lo hi1 hi2 : Nat}
    (hhi : hi1 ≤ hi2) (hagree : ∀ x, lo ≤ x → x < hi1 → code2 x = code1 x)
    {n : Nat} {c1 : Nat × List Nat} {s1 : St} {c2 : Nat × List Nat} {s2 : St}
    (h : ReachI code1 lo hi1 n c1 s1 c2 s2) : ReachI code2 lo hi2 n c1 s1 c2 s2 := by
  induction h with
  | zero => exact ReachI.zero _ _
  | step hhlo hhlt histep hhlo1 hhle1 hrest ih =>
      have histep2 := (istep_congr (hagree _ hhlo hhlt)).trans histep
      exact ReachI.step hhlo (Nat.lt_of_lt_of_le hhlt hhi) histep2 hhlo1
        (Nat.le_trans hhle1 hhi) ih

/-! ## Compilación: longitud y bloque de instrucciones -/

/-- Longitud del código de un programa. -/
def clen : Prog → Nat
  | Prog.act _ => 1
  | Prog.seq p q => clen p + clen q
  | Prog.ift _ p q => 1 + clen p + 1 + clen q
  | Prog.rep _ p => 1 + clen p + 1
  | Prog.repN _ p => 1 + clen p + 1

/-- Código de `p` colocado en la dirección base `a`: instrucción en la dirección `x`. -/
def cblock : Prog → Nat → Nat → Instr
  | Prog.act o, _, _ => Instr.doOp o
  | Prog.seq p q, a, x => if x < a + clen p then cblock p a x else cblock q (a + clen p) x
  | Prog.ift c p q, a, x =>
      if x = a then Instr.br c (a + 1 + clen p + 1)
      else if x < a + 1 + clen p then cblock p (a + 1) x
      else if x = a + 1 + clen p then Instr.jmp (a + 1 + clen p + 1 + clen q)
      else cblock q (a + 1 + clen p + 1) x
  | Prog.rep n p, a, x =>
      if x = a then Instr.enter n (a + 1 + clen p + 1)
      else if x < a + 1 + clen p then cblock p (a + 1) x
      else Instr.loopStep (a + 1 + clen p + 1) (a + 1)
  | Prog.repN b p, a, x =>
      if x = a then Instr.enterB b (a + 1 + clen p + 1)
      else if x < a + 1 + clen p then cblock p (a + 1) x
      else Instr.loopStep (a + 1 + clen p + 1) (a + 1)

/-! ## Acuerdo del bloque con sus sub-bloques -/

theorem cblock_seq_left (p q : Prog) (a x : Nat) (h : x < a + clen p) :
    cblock (Prog.seq p q) a x = cblock p a x := by
  show (if x < a + clen p then cblock p a x else cblock q (a + clen p) x) = _
  rw [if_pos h]

theorem cblock_seq_right (p q : Prog) (a x : Nat) (hx : a + clen p ≤ x) :
    cblock (Prog.seq p q) a x = cblock q (a + clen p) x := by
  show (if x < a + clen p then cblock p a x else cblock q (a + clen p) x) = _
  rw [if_neg (by omega)]

theorem cblock_ift_head (c : Cond) (p q : Prog) (a : Nat) :
    cblock (Prog.ift c p q) a a = Instr.br c (a + 1 + clen p + 1) := by
  show (if a = a then Instr.br c (a + 1 + clen p + 1)
      else if a < a + 1 + clen p then cblock p (a + 1) a
      else if a = a + 1 + clen p then Instr.jmp (a + 1 + clen p + 1 + clen q)
      else cblock q (a + 1 + clen p + 1) a) = _
  rw [if_pos rfl]

theorem cblock_ift_p (c : Cond) (p q : Prog) (a x : Nat)
    (h1 : a < x) (h2 : x < a + 1 + clen p) :
    cblock (Prog.ift c p q) a x = cblock p (a + 1) x := by
  show (if x = a then Instr.br c (a + 1 + clen p + 1)
      else if x < a + 1 + clen p then cblock p (a + 1) x
      else if x = a + 1 + clen p then Instr.jmp (a + 1 + clen p + 1 + clen q)
      else cblock q (a + 1 + clen p + 1) x) = _
  rw [if_neg (by omega), if_pos h2]

theorem cblock_ift_jmp (c : Cond) (p q : Prog) (a : Nat) :
    cblock (Prog.ift c p q) a (a + 1 + clen p)
      = Instr.jmp (a + 1 + clen p + 1 + clen q) := by
  show (if a + 1 + clen p = a then Instr.br c (a + 1 + clen p + 1)
      else if a + 1 + clen p < a + 1 + clen p then cblock p (a + 1) (a + 1 + clen p)
      else if a + 1 + clen p = a + 1 + clen p
        then Instr.jmp (a + 1 + clen p + 1 + clen q)
      else cblock q (a + 1 + clen p + 1) (a + 1 + clen p)) = _
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem cblock_ift_q (c : Cond) (p q : Prog) (a x : Nat)
    (h : a + 1 + clen p + 1 ≤ x) :
    cblock (Prog.ift c p q) a x = cblock q (a + 1 + clen p + 1) x := by
  show (if x = a then Instr.br c (a + 1 + clen p + 1)
      else if x < a + 1 + clen p then cblock p (a + 1) x
      else if x = a + 1 + clen p then Instr.jmp (a + 1 + clen p + 1 + clen q)
      else cblock q (a + 1 + clen p + 1) x) = _
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem cblock_rep_head (n : Nat) (p : Prog) (a : Nat) :
    cblock (Prog.rep n p) a a = Instr.enter n (a + 1 + clen p + 1) := by
  show (if a = a then Instr.enter n (a + 1 + clen p + 1)
      else if a < a + 1 + clen p then cblock p (a + 1) a
      else Instr.loopStep (a + 1 + clen p + 1) (a + 1)) = _
  rw [if_pos rfl]

theorem cblock_rep_p (n : Nat) (p : Prog) (a x : Nat)
    (h1 : a < x) (h2 : x < a + 1 + clen p) :
    cblock (Prog.rep n p) a x = cblock p (a + 1) x := by
  show (if x = a then Instr.enter n (a + 1 + clen p + 1)
      else if x < a + 1 + clen p then cblock p (a + 1) x
      else Instr.loopStep (a + 1 + clen p + 1) (a + 1)) = _
  rw [if_neg (by omega), if_pos h2]

theorem cblock_rep_loop (n : Nat) (p : Prog) (a : Nat) :
    cblock (Prog.rep n p) a (a + 1 + clen p)
      = Instr.loopStep (a + 1 + clen p + 1) (a + 1) := by
  show (if a + 1 + clen p = a then Instr.enter n (a + 1 + clen p + 1)
      else if a + 1 + clen p < a + 1 + clen p then cblock p (a + 1) (a + 1 + clen p)
      else Instr.loopStep (a + 1 + clen p + 1) (a + 1)) = _
  rw [if_neg (by omega), if_neg (by omega)]

theorem cblock_repN_head (b : Bound) (p : Prog) (a : Nat) :
    cblock (Prog.repN b p) a a = Instr.enterB b (a + 1 + clen p + 1) := by
  show (if a = a then Instr.enterB b (a + 1 + clen p + 1)
      else if a < a + 1 + clen p then cblock p (a + 1) a
      else Instr.loopStep (a + 1 + clen p + 1) (a + 1)) = _
  rw [if_pos rfl]

theorem cblock_repN_p (b : Bound) (p : Prog) (a x : Nat)
    (h1 : a < x) (h2 : x < a + 1 + clen p) :
    cblock (Prog.repN b p) a x = cblock p (a + 1) x := by
  show (if x = a then Instr.enterB b (a + 1 + clen p + 1)
      else if x < a + 1 + clen p then cblock p (a + 1) x
      else Instr.loopStep (a + 1 + clen p + 1) (a + 1)) = _
  rw [if_neg (by omega), if_pos h2]

theorem cblock_repN_loop (b : Bound) (p : Prog) (a : Nat) :
    cblock (Prog.repN b p) a (a + 1 + clen p)
      = Instr.loopStep (a + 1 + clen p + 1) (a + 1) := by
  show (if a + 1 + clen p = a then Instr.enterB b (a + 1 + clen p + 1)
      else if a + 1 + clen p < a + 1 + clen p then cblock p (a + 1) (a + 1 + clen p)
      else Instr.loopStep (a + 1 + clen p + 1) (a + 1)) = _
  rw [if_neg (by omega), if_neg (by omega)]

/-- `loopStep` con contador `c ≤ 1`: sale del bucle y desapila. -/
theorem istepI_loopStep_exit (e bp pc : Nat) (c : Nat) (rest : List Nat) (s : St)
    (h : c ≤ 1) :
    istepI (Instr.loopStep e bp) pc (c :: rest) s = ((e, rest), s, 0) := by
  simp only [istepI]
  rw [if_pos h]

/-- `loopStep` con contador `c > 1`: decrementa y salta al cuerpo. -/
theorem istepI_loopStep_body (e bp pc : Nat) (c : Nat) (rest : List Nat) (s : St)
    (h : ¬ (c ≤ 1)) :
    istepI (Instr.loopStep e bp) pc (c :: rest) s = ((bp, (c - 1) :: rest), s, 0) := by
  simp only [istepI]
  rw [if_neg h]

/-! ## Cota de pasos -/

/-- Cota de pasos del código plano: lineal en `L` (cotas de bucle) y en los literales. -/
def ibound : Prog → Nat → Nat
  | Prog.act _, _ => 1
  | Prog.seq p q, L => ibound p L + ibound q L
  | Prog.ift _ p q, L => 1 + ibound p L + ibound q L + 1
  | Prog.rep n p, L => 1 + n * (ibound p L + 1)
  | Prog.repN _ p, L => 1 + (L + 1) * (ibound p L + 1)

/-! ## Enunciados de corrección -/

/-- Corrección del bloque de `p`: de `(a, cs)` a `(a + clen p, cs)` con `run p`. -/
def FlatExec (p : Prog) : Prop :=
  ∀ (a : Nat) (cs : List Nat) (s : St) (L : Nat),
    L0 s + 2 * Prog.cost p s ≤ L →
    ∃ n, n ≤ ibound p L
      ∧ ReachI (cblock p a) a (a + clen p) n (a, cs) s (a + clen p, cs) (Prog.run p s)

/-- Corrección del bucle: con contador `k ≥ 1` en la pila, el código de `rep` ejecuta
`iter k (run p)` y sale con la pila restaurada. -/
def FlatLoop (p : Prog) : Prop :=
  ∀ (a k : Nat) (rest : List Nat) (s : St) (L : Nat),
    1 ≤ k → L0 s + 2 * iterCost k (Prog.run p) (Prog.cost p) s ≤ L →
    ∃ m, m ≤ k * (ibound p L + 1)
      ∧ ReachI (cblock (Prog.rep 0 p) a) (a + 1) (a + 1 + clen p + 1) m
          (a + 1, k :: rest) s (a + 1 + clen p + 1, rest)
          (iter k (Prog.run p) s)

/-! ## El bucle a partir de la corrección del cuerpo -/

/-- Paso del bucle: de contador `j` a contador `j+1`. -/
theorem flat_loop_step (p : Prog) (hE : FlatExec p) {j : Nat}
    (a : Nat)
    (ih : ∀ (rest : List Nat) (s : St) (L : Nat),
      1 ≤ j → L0 s + 2 * iterCost j (Prog.run p) (Prog.cost p) s ≤ L →
      ∃ m, m ≤ j * (ibound p L + 1)
        ∧ ReachI (cblock (Prog.rep 0 p) a) (a + 1) (a + 1 + clen p + 1) m
            (a + 1, j :: rest) s (a + 1 + clen p + 1, rest)
            (iter j (Prog.run p) s))
    (rest : List Nat) (s : St) (L : Nat)
    (hk : 1 ≤ j + 1)
    (hL : L0 s + 2 * iterCost (j + 1) (Prog.run p) (Prog.cost p) s ≤ L) :
    ∃ m, m ≤ (j + 1) * (ibound p L + 1)
      ∧ ReachI (cblock (Prog.rep 0 p) a) (a + 1) (a + 1 + clen p + 1) m
          (a + 1, (j + 1) :: rest) s (a + 1 + clen p + 1, rest)
          (iter (j + 1) (Prog.run p) s) := by
  -- coste del cuerpo
  have hcost1 : L0 s + 2 * Prog.cost p s ≤ L := by
    have hiter : iterCost (j + 1) (Prog.run p) (Prog.cost p) s
        = Prog.cost p s + iterCost j (Prog.run p) (Prog.cost p) (Prog.run p s) := rfl
    omega
  -- cuerpo `p` desde `a + 1`
  obtain ⟨m1, hm1, hR1⟩ := hE (a + 1) ((j + 1) :: rest) s L hcost1
  -- levantar el cuerpo al bloque `rep 0 p`
  have hhi1 : a + 1 + clen p ≤ a + 1 + clen p + 1 := Nat.le_succ _
  have hlo1 : a + 1 ≤ a + 1 := Nat.le_refl _
  have hagree1 : ∀ x, a + 1 ≤ x → x < a + 1 + clen p →
      cblock (Prog.rep 0 p) a x = cblock p (a + 1) x := by
    intro x hx1 hx2
    exact cblock_rep_p 0 p a x (by omega) hx2
  have hR1' : ReachI (cblock (Prog.rep 0 p) a) (a + 1) (a + 1 + clen p + 1) m1
      (a + 1, (j + 1) :: rest) s (a + 1 + clen p, (j + 1) :: rest) (Prog.run p s) :=
    ReachI_lift (lo := a + 1) (hi1 := a + 1 + clen p) (hi2 := a + 1 + clen p + 1)
      hhi1 hagree1 hR1
  -- el `loopStep` en `a + 1 + clen p`
  have hloop : cblock (Prog.rep 0 p) a (a + 1 + clen p)
      = Instr.loopStep (a + 1 + clen p + 1) (a + 1) := cblock_rep_loop 0 p a
  have hguard1 : a + 1 ≤ a + 1 + clen p := by omega
  have hguard2 : a + 1 + clen p < a + 1 + clen p + 1 := by omega
  cases j with
  | zero =>
      -- contador 1: sale del bucle
      have hstep : istep (cblock (Prog.rep 0 p) a) (a + 1 + clen p)
          (1 :: rest) (Prog.run p s)
          = ((a + 1 + clen p + 1, rest), Prog.run p s, 0) := by
        simp only [istep, hloop]
        exact istepI_loopStep_exit (a + 1 + clen p + 1) (a + 1) (a + 1 + clen p)
          1 rest (Prog.run p s) (Nat.le_refl 1)
      have hmid : ReachI (cblock (Prog.rep 0 p) a) (a + 1) (a + 1 + clen p + 1)
          (m1 + 1) (a + 1, 1 :: rest) s (a + 1 + clen p + 1, rest)
          (Prog.run p s) :=
        ReachI.trans hR1' (ReachI.step hguard1 hguard2 hstep (by omega)
          (Nat.le_refl _) (ReachI.zero _ _))
      refine ⟨m1 + 1, ?_, ?_⟩
      · have hone : (0 + 1) * (ibound p L + 1) = ibound p L + 1 := by
          rw [Nat.zero_add, Nat.one_mul]
        omega
      · exact hmid
  | succ i =>
      -- contador `i + 2 ≥ 2`: decrece y vuelve al cuerpo
      have hstep : istep (cblock (Prog.rep 0 p) a) (a + 1 + clen p)
          ((i + 1 + 1) :: rest) (Prog.run p s)
          = ((a + 1, (i + 1) :: rest), Prog.run p s, 0) := by
        simp only [istep, hloop]
        have hnot : ¬ (i + 1 + 1 ≤ 1) := by omega
        have h := istepI_loopStep_body (a + 1 + clen p + 1) (a + 1) (a + 1 + clen p)
          (i + 1 + 1) rest (Prog.run p s) hnot
        simpa using h
      have hmid : ReachI (cblock (Prog.rep 0 p) a) (a + 1) (a + 1 + clen p + 1)
          (m1 + 1) (a + 1, (i + 1 + 1) :: rest) s (a + 1, (i + 1) :: rest)
          (Prog.run p s) :=
        ReachI.trans hR1' (ReachI.step hguard1 hguard2 hstep (by omega)
          (by omega) (ReachI.zero _ _))
      -- IH con contador `i + 1`
      have hcost2 : L0 (Prog.run p s)
          + 2 * iterCost (i + 1) (Prog.run p) (Prog.cost p) (Prog.run p s) ≤ L := by
        have hlen := L0_run_le p s
        have hh : L0 s + 2 * (Prog.cost p s
            + iterCost (i + 1) (Prog.run p) (Prog.cost p) (Prog.run p s)) ≤ L := hL
        omega
      obtain ⟨m2, hm2, hR2⟩ := ih rest (Prog.run p s) L (by omega) hcost2
      have hiter_eq : iter (i + 1) (Prog.run p) (Prog.run p s)
          = iter (i + 1 + 1) (Prog.run p) s :=
        (iter_comm (i + 1) (Prog.run p) s).trans
          (iter_succ (i + 1) (Prog.run p) s).symm
      rw [hiter_eq] at hR2
      refine ⟨(m1 + 1) + m2, ?_, ?_⟩
      · have hmul : (i + 1 + 1) * (ibound p L + 1)
            = (ibound p L + 1) + (i + 1) * (ibound p L + 1) := by
          have h1 : i + 1 + 1 = 1 + (i + 1) := by omega
          rw [h1, Nat.add_mul, Nat.one_mul]
        omega
      · exact ReachI.trans hmid hR2

/-- **El bucle**: `FlatLoop` se sigue de `FlatExec`. -/
theorem flat_loop_of_exec (p : Prog) (hE : FlatExec p) : FlatLoop p := by
  intro a k
  induction k with
  | zero => intro rest s L hk; omega
  | succ j ih =>
      intro rest s L hk
      exact flat_loop_step p hE a ih rest s L hk

/-! ## Teorema principal: `FlatExec p ∧ FlatLoop p` -/

theorem flat_all : (p : Prog) → FlatExec p ∧ FlatLoop p
  | Prog.act o => by
      have hE : FlatExec (Prog.act o) := by
        intro a cs s L hL
        refine ⟨1, ?_, ?_⟩
        · show 1 ≤ 1
          exact Nat.le_refl 1
        · have hcode : cblock (Prog.act o) a a = Instr.doOp o := rfl
          have hstep : istep (cblock (Prog.act o) a) a cs s
              = ((a + 1, cs), execOp o s, 1) := by
            simp only [istep, hcode, istepI]
          have hlt : a < a + clen (Prog.act o) := by
            show a < a + 1
            omega
          exact ReachI.step (Nat.le_refl a) hlt hstep (by omega) (by omega)
            (ReachI.zero _ _)
      exact ⟨hE, flat_loop_of_exec (Prog.act o) hE⟩
  | Prog.seq p q => by
      obtain ⟨hpE, hpL⟩ := flat_all p
      obtain ⟨hqE, hqL⟩ := flat_all q
      have hE : FlatExec (Prog.seq p q) := by
        intro a cs s L hL
        have hL' : L0 s + 2 * (Prog.cost p s + Prog.cost q (Prog.run p s)) ≤ L := hL
        have h1 : L0 s + 2 * Prog.cost p s ≤ L := by omega
        obtain ⟨n1, hn1, hR1⟩ := hpE a cs s L h1
        have hR1' : ReachI (cblock (Prog.seq p q) a) a (a + clen (Prog.seq p q)) n1
            (a, cs) s (a + clen p, cs) (Prog.run p s) :=
          ReachI_lift (hi1 := a + clen p) (hi2 := a + clen (Prog.seq p q))
            (by show a + clen p ≤ a + (clen p + clen q); omega)
            (fun x _ hx => cblock_seq_left p q a x hx) hR1
        have h2 : L0 (Prog.run p s) + 2 * Prog.cost q (Prog.run p s) ≤ L := by
          have hlen := L0_run_le p s
          omega
        obtain ⟨n2, hn2, hR2⟩ := hqE (a + clen p) cs (Prog.run p s) L h2
        have hR2' : ReachI (cblock (Prog.seq p q) a) (a + clen p)
            (a + clen (Prog.seq p q)) n2 (a + clen p, cs) (Prog.run p s)
            (a + clen p + clen q, cs) (Prog.run q (Prog.run p s)) :=
          ReachI_lift (lo := a + clen p)
            (hi1 := a + clen p + clen q) (hi2 := a + clen (Prog.seq p q))
            (by show a + clen p + clen q ≤ a + (clen p + clen q); omega)
            (fun x hx _ => cblock_seq_right p q a x hx) hR2
        have hR2'' : ReachI (cblock (Prog.seq p q) a) a (a + clen (Prog.seq p q)) n2
            (a + clen p, cs) (Prog.run p s)
            (a + clen p + clen q, cs) (Prog.run q (Prog.run p s)) :=
          ReachI_weaken (lo1 := a + clen p) (lo2 := a)
            (by omega) (Nat.le_refl _) hR2'
        refine ⟨n1 + n2, ?_, ?_⟩
        · show n1 + n2 ≤ ibound p L + ibound q L
          omega
        · have hpc : a + clen p + clen q = a + clen (Prog.seq p q) := by
            show a + clen p + clen q = a + (clen p + clen q)
            omega
          rw [hpc] at hR2''
          exact ReachI.trans hR1' hR2''
      exact ⟨hE, flat_loop_of_exec (Prog.seq p q) hE⟩
  | Prog.ift c p q => by
      obtain ⟨hpE, hpL⟩ := flat_all p
      obtain ⟨hqE, hqL⟩ := flat_all q
      have hE : FlatExec (Prog.ift c p q) := by
        intro a cs s L hL
        have hL' : L0 s
            + 2 * (1 + (if c.eval s then Prog.cost p s else Prog.cost q s)) ≤ L := hL
        have hcode : cblock (Prog.ift c p q) a a = Instr.br c (a + 1 + clen p + 1) :=
          cblock_ift_head c p q a
        have hlt : a < a + clen (Prog.ift c p q) := by
          show a < a + (1 + clen p + 1 + clen q)
          omega
        by_cases hb : c.eval s = true
        · have hstep : istep (cblock (Prog.ift c p q) a) a cs s
              = ((a + 1, cs), s, 1) := by
            simp only [istep, hcode, istepI]
            simp [hb]
          have hone : ReachI (cblock (Prog.ift c p q) a) a
              (a + clen (Prog.ift c p q)) 1 (a, cs) s (a + 1, cs) s :=
            ReachI.step (Nat.le_refl a) hlt hstep (by omega) (by omega)
              (ReachI.zero _ _)
          have h1 : L0 s + 2 * Prog.cost p s ≤ L := by
            rw [if_pos hb] at hL'
            omega
          obtain ⟨n1, hn1, hR1⟩ := hpE (a + 1) cs s L h1
          have hR1' : ReachI (cblock (Prog.ift c p q) a) (a + 1)
              (a + clen (Prog.ift c p q)) n1 (a + 1, cs) s
              (a + 1 + clen p, cs) (Prog.run p s) :=
            ReachI_lift (lo := a + 1) (hi1 := a + 1 + clen p)
              (hi2 := a + clen (Prog.ift c p q))
              (by show a + 1 + clen p ≤ a + (1 + clen p + 1 + clen q); omega)
              (fun x hx1 hx2 => cblock_ift_p c p q a x (by omega) hx2) hR1
          have hR1'' : ReachI (cblock (Prog.ift c p q) a) a
              (a + clen (Prog.ift c p q)) n1 (a + 1, cs) s
              (a + 1 + clen p, cs) (Prog.run p s) :=
            ReachI_weaken (lo1 := a + 1) (lo2 := a) (by omega) (Nat.le_refl _) hR1'
          have hjmp : cblock (Prog.ift c p q) a (a + 1 + clen p)
              = Instr.jmp (a + 1 + clen p + 1 + clen q) := cblock_ift_jmp c p q a
          have hstep2 : istep (cblock (Prog.ift c p q) a) (a + 1 + clen p) cs
              (Prog.run p s)
              = ((a + 1 + clen p + 1 + clen q, cs), Prog.run p s, 0) := by
            simp only [istep, hjmp, istepI]
          have hlt2 : a + 1 + clen p < a + clen (Prog.ift c p q) := by
            show a + 1 + clen p < a + (1 + clen p + 1 + clen q)
            omega
          have hjump : ReachI (cblock (Prog.ift c p q) a) a
              (a + clen (Prog.ift c p q)) 1 (a + 1 + clen p, cs) (Prog.run p s)
              (a + 1 + clen p + 1 + clen q, cs) (Prog.run p s) :=
            ReachI.step (by omega) hlt2 hstep2 (by omega)
              (by show a + 1 + clen p + 1 + clen q ≤ a + (1 + clen p + 1 + clen q); omega)
              (ReachI.zero _ _)
          refine ⟨1 + (n1 + 1), ?_, ?_⟩
          · show 1 + (n1 + 1) ≤ 1 + ibound p L + ibound q L + 1
            omega
          · have hpc : a + clen (Prog.ift c p q) = a + 1 + clen p + 1 + clen q := by
              show a + (1 + clen p + 1 + clen q) = a + 1 + clen p + 1 + clen q
              omega
            have hsteps : 1 + n1 + 1 = 1 + (n1 + 1) := by omega
            have hfin := ReachI.trans (ReachI.trans hone hR1'') hjump
            rw [hsteps] at hfin
            have hrun : Prog.run (Prog.ift c p q) s = Prog.run p s := by
              show (if c.eval s then Prog.run p s else Prog.run q s) = _
              rw [if_pos hb]
            rw [hpc] at hfin
            rw [hpc, hrun]
            exact hfin
        · have hbf : c.eval s = false := by
            cases hh : c.eval s <;> simp_all
          have hstep : istep (cblock (Prog.ift c p q) a) a cs s
              = ((a + 1 + clen p + 1, cs), s, 1) := by
            simp only [istep, hcode, istepI]
            simp [hbf]
          have hone : ReachI (cblock (Prog.ift c p q) a) a
              (a + clen (Prog.ift c p q)) 1 (a, cs) s
              (a + 1 + clen p + 1, cs) s :=
            ReachI.step (Nat.le_refl a) hlt hstep (by omega)
              (by show a + 1 + clen p + 1 ≤ a + (1 + clen p + 1 + clen q); omega)
              (ReachI.zero _ _)
          have h1 : L0 s + 2 * Prog.cost q s ≤ L := by
            rw [if_neg (by simp [hbf])] at hL'
            omega
          obtain ⟨n2, hn2, hR2⟩ := hqE (a + 1 + clen p + 1) cs s L h1
          have hR2' : ReachI (cblock (Prog.ift c p q) a) (a + 1 + clen p + 1)
              (a + clen (Prog.ift c p q)) n2 (a + 1 + clen p + 1, cs) s
              (a + 1 + clen p + 1 + clen q, cs) (Prog.run q s) :=
            ReachI_lift (lo := a + 1 + clen p + 1)
              (hi1 := a + 1 + clen p + 1 + clen q)
              (hi2 := a + clen (Prog.ift c p q))
              (by show a + 1 + clen p + 1 + clen q
                    ≤ a + (1 + clen p + 1 + clen q); omega)
              (fun x hx _ => cblock_ift_q c p q a x hx) hR2
          have hR2'' : ReachI (cblock (Prog.ift c p q) a) a
              (a + clen (Prog.ift c p q)) n2 (a + 1 + clen p + 1, cs) s
              (a + 1 + clen p + 1 + clen q, cs) (Prog.run q s) :=
            ReachI_weaken (lo1 := a + 1 + clen p + 1) (lo2 := a) (by omega)
              (Nat.le_refl _) hR2'
          refine ⟨1 + n2, ?_, ?_⟩
          · show 1 + n2 ≤ 1 + ibound p L + ibound q L + 1
            omega
          · have hpc : a + clen (Prog.ift c p q) = a + 1 + clen p + 1 + clen q := by
              show a + (1 + clen p + 1 + clen q) = a + 1 + clen p + 1 + clen q
              omega
            have hfin := ReachI.trans hone hR2''
            have hrun : Prog.run (Prog.ift c p q) s = Prog.run q s := by
              show (if c.eval s then Prog.run p s else Prog.run q s) = _
              rw [if_neg (by simp [hbf])]
            rw [hpc] at hfin
            rw [hpc, hrun]
            exact hfin
      exact ⟨hE, flat_loop_of_exec (Prog.ift c p q) hE⟩
  | Prog.rep n p => by
      obtain ⟨hpE, hpL⟩ := flat_all p
      have hE : FlatExec (Prog.rep n p) := by
        intro a cs s L hL
        have hcode : cblock (Prog.rep n p) a a = Instr.enter n (a + 1 + clen p + 1) :=
          cblock_rep_head n p a
        have hlt : a < a + clen (Prog.rep n p) := by
          show a < a + (1 + clen p + 1)
          omega
        have hle : a + 1 + clen p + 1 ≤ a + clen (Prog.rep n p) := by
          show a + 1 + clen p + 1 ≤ a + (1 + clen p + 1)
          omega
        cases n with
        | zero =>
            have hstep : istep (cblock (Prog.rep 0 p) a) a cs s
                = ((a + 1 + clen p + 1, cs), s, 0) := by
              simp only [istep, hcode, istepI]
              simp
            have hpc : a + 1 + clen p + 1 = a + clen (Prog.rep 0 p) := by
              show a + 1 + clen p + 1 = a + (1 + clen p + 1)
              omega
            refine ⟨1, ?_, ?_⟩
            · show 1 ≤ 1 + 0 * (ibound p L + 1)
              omega
            · have hR := ReachI.step (Nat.le_refl a) hlt hstep (by omega) hle
                (ReachI.zero _ _)
              rw [hpc] at hR
              exact hR
        | succ m =>
            have hstep : istep (cblock (Prog.rep (m + 1) p) a) a cs s
                = ((a + 1, (m + 1) :: cs), s, 0) := by
              simp only [istep, hcode, istepI]
              have hne : ¬ (m + 1 = 0) := by omega
              simp [hne]
            have hone : ReachI (cblock (Prog.rep (m + 1) p) a) a
                (a + clen (Prog.rep (m + 1) p)) 1 (a, cs) s
                (a + 1, (m + 1) :: cs) s :=
              ReachI.step (Nat.le_refl a) hlt hstep (by omega) (by omega)
                (ReachI.zero _ _)
            obtain ⟨mm, hmm, hRloop⟩ :=
              hpL a (m + 1) cs s L (by omega) (by exact hL)
            -- levantar el bucle al bloque `rep (m+1) p`
            have hRloop' : ReachI (cblock (Prog.rep (m + 1) p) a) (a + 1)
                (a + clen (Prog.rep (m + 1) p)) mm (a + 1, (m + 1) :: cs) s
                (a + 1 + clen p + 1, cs) (iter (m + 1) (Prog.run p) s) :=
              ReachI_lift (code1 := cblock (Prog.rep 0 p) a) (lo := a + 1)
                (hi1 := a + 1 + clen p + 1) (hi2 := a + clen (Prog.rep (m + 1) p))
                (by show a + 1 + clen p + 1 ≤ a + (1 + clen p + 1); omega)
                (fun x hx1 hx2 => by
                  by_cases hx : x < a + 1 + clen p
                  · rw [cblock_rep_p (m + 1) p a x (by omega) hx,
                      cblock_rep_p 0 p a x (by omega) hx]
                  · have hxe : x = a + 1 + clen p := by omega
                    subst hxe
                    rw [cblock_rep_loop (m + 1) p a, cblock_rep_loop 0 p a])
                hRloop
            have hRloop'' : ReachI (cblock (Prog.rep (m + 1) p) a) a
                (a + clen (Prog.rep (m + 1) p)) mm (a + 1, (m + 1) :: cs) s
                (a + 1 + clen p + 1, cs) (iter (m + 1) (Prog.run p) s) :=
              ReachI_weaken (lo1 := a + 1) (lo2 := a) (by omega) (Nat.le_refl _)
                hRloop'
            have hpc : a + 1 + clen p + 1 = a + clen (Prog.rep (m + 1) p) := by
              show a + 1 + clen p + 1 = a + (1 + clen p + 1)
              omega
            refine ⟨1 + mm, ?_, ?_⟩
            · show 1 + mm ≤ 1 + (m + 1) * (ibound p L + 1)
              omega
            · rw [hpc] at hRloop''
              exact ReachI.trans hone hRloop''
      exact ⟨hE, flat_loop_of_exec (Prog.rep n p) hE⟩
  | Prog.repN b p => by
      obtain ⟨hpE, hpL⟩ := flat_all p
      have hE : FlatExec (Prog.repN b p) := by
        intro a cs s L hL
        have hcode : cblock (Prog.repN b p) a a = Instr.enterB b (a + 1 + clen p + 1) :=
          cblock_repN_head b p a
        have hlt : a < a + clen (Prog.repN b p) := by
          show a < a + (1 + clen p + 1)
          omega
        have hle : a + 1 + clen p + 1 ≤ a + clen (Prog.repN b p) := by
          show a + 1 + clen p + 1 ≤ a + (1 + clen p + 1)
          omega
        have hkL : Bound.val b s ≤ L := by
          have h1 := bound_val_le_L0 b s
          omega
        cases hk : Bound.val b s with
        | zero =>
            have hstep : istep (cblock (Prog.repN b p) a) a cs s
                = ((a + 1 + clen p + 1, cs), s, 0) := by
              simp only [istep, hcode, istepI, hk]
              simp
            have hpc : a + 1 + clen p + 1 = a + clen (Prog.repN b p) := by
              show a + 1 + clen p + 1 = a + (1 + clen p + 1)
              omega
            refine ⟨1, ?_, ?_⟩
            · show 1 ≤ 1 + (L + 1) * (ibound p L + 1)
              omega
            · have hR := ReachI.step (Nat.le_refl a) hlt hstep (by omega) hle
                (ReachI.zero _ _)
              rw [hpc] at hR
              show ReachI (cblock (Prog.repN b p) a) a (a + clen (Prog.repN b p)) 1
                (a, cs) s (a + clen (Prog.repN b p), cs)
                (iter (Bound.val b s) (Prog.run p) s)
              rw [hk]
              exact hR
        | succ m =>
            have hstep : istep (cblock (Prog.repN b p) a) a cs s
                = ((a + 1, (m + 1) :: cs), s, 0) := by
              simp only [istep, hcode, istepI, hk]
              have hne : ¬ (m + 1 = 0) := by omega
              simp [hne]
            have hone : ReachI (cblock (Prog.repN b p) a) a
                (a + clen (Prog.repN b p)) 1 (a, cs) s (a + 1, (m + 1) :: cs) s :=
              ReachI.step (Nat.le_refl a) hlt hstep (by omega) (by omega)
                (ReachI.zero _ _)
            have hLloop : L0 s
                + 2 * iterCost (m + 1) (Prog.run p) (Prog.cost p) s ≤ L := by
              rw [← hk]
              exact hL
            obtain ⟨mm, hmm, hRloop⟩ :=
              hpL a (m + 1) cs s L (by omega) hLloop
            have hRloop' : ReachI (cblock (Prog.repN b p) a) (a + 1)
                (a + clen (Prog.repN b p)) mm (a + 1, (m + 1) :: cs) s
                (a + 1 + clen p + 1, cs) (iter (m + 1) (Prog.run p) s) :=
              ReachI_lift (code1 := cblock (Prog.rep 0 p) a) (lo := a + 1)
                (hi1 := a + 1 + clen p + 1) (hi2 := a + clen (Prog.repN b p))
                (by show a + 1 + clen p + 1 ≤ a + (1 + clen p + 1); omega)
                (fun x hx1 hx2 => by
                  by_cases hx : x < a + 1 + clen p
                  · rw [cblock_repN_p b p a x (by omega) hx,
                      cblock_rep_p 0 p a x (by omega) hx]
                  · have hxe : x = a + 1 + clen p := by omega
                    subst hxe
                    rw [cblock_repN_loop b p a, cblock_rep_loop 0 p a])
                hRloop
            have hRloop'' : ReachI (cblock (Prog.repN b p) a) a
                (a + clen (Prog.repN b p)) mm (a + 1, (m + 1) :: cs) s
                (a + 1 + clen p + 1, cs) (iter (m + 1) (Prog.run p) s) :=
              ReachI_weaken (lo1 := a + 1) (lo2 := a) (by omega) (Nat.le_refl _)
                hRloop'
            have hpc : a + 1 + clen p + 1 = a + clen (Prog.repN b p) := by
              show a + 1 + clen p + 1 = a + (1 + clen p + 1)
              omega
            refine ⟨1 + mm, ?_, ?_⟩
            · show 1 + mm ≤ 1 + (L + 1) * (ibound p L + 1)
              have hle2 : m + 1 ≤ L + 1 := by omega
              have hmul : (m + 1) * (ibound p L + 1) ≤ (L + 1) * (ibound p L + 1) :=
                Nat.mul_le_mul_right _ hle2
              omega
            · rw [hpc] at hRloop''
              have hfin := ReachI.trans hone hRloop''
              show ReachI (cblock (Prog.repN b p) a) a (a + clen (Prog.repN b p))
                (1 + mm) (a, cs) s (a + clen (Prog.repN b p), cs)
                (iter (Bound.val b s) (Prog.run p) s)
              rw [hk]
              exact hfin
      exact ⟨hE, flat_loop_of_exec (Prog.repN b p) hE⟩

/-- **Corrección de la compilación**: el bloque `cblock p a` lleva de `(a, cs)` a
`(a + clen p, cs)` con el estado `Prog.run p s` en a lo sumo `ibound p L` pasos. -/
theorem flat_exec (p : Prog) : FlatExec p :=
  (flat_all p).1

end Riveros.Cx
