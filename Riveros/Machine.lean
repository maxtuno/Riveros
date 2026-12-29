import Riveros.Complexity

/-!
# P14.4 (etapa 1) — Máquina de pasos elementales para `Prog`

Cook–Levin exige codificar **la computación de un programa arbitrario** como una
relación *local* entre configuraciones consecutivas. `Prog.run` es una recursión
estructural sobre el árbol del programa; para tener una noción de «configuración» hay que
hacer explícito el **control**.

Aquí se define una máquina de pasos elementales cuya configuración es
`(pila de marcos, estado)` con

- `Frame.exec p`: ejecutar el programa `p`;
- `Frame.loop k p`: repetir `k` veces el programa `p`;

y una transición `mstep` (con su coste: 1 para las operaciones elementales y las
decisiones de bifurcación, 0 para los desplegados estructurales). Se demuestra:

- **`reach_exec`**: desde `[Frame.exec p]` se alcanza `[]` con el estado `Prog.run p s`,
  en un número de pasos acotado por `stepBound p L`, si `L0 s + 2 * Prog.cost p s ≤ L`.
- **`Reach`** es la relación de alcanzabilidad (pasos); **`stepBound`** es la cota de pasos
  (polinómica en las longitudes del estado).

Auxiliares:

- `L0 s = |input| + |wit| + |aux| + read + wread` (medida de tamaño del estado);
- `L0_execOp_le`: cada operación elemental aumenta `L0` a lo sumo en 1;
- `L0_run_le`: `L0 (run p s) ≤ L0 s + cost p s`;
- `iterCost_add`, `iterCost_mono_le`: el coste de iteraciones se suma.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## Medida de tamaño del estado -/

/-- Tamaño de las cintas (sin cursores). -/
def ML (s : St) : Nat := max s.input.length (max s.wit.length s.aux.length)

/-- Tamaño total de un estado: cintas (máximo de sus longitudes) y cursores. -/
def L0 (s : St) : Nat := ML s + s.read + s.wread

theorem L0_ge_input (s : St) : s.input.length ≤ L0 s := by
  have h : s.input.length ≤ ML s := Nat.le_max_left _ _
  show s.input.length ≤ ML s + s.read + s.wread
  omega

theorem L0_ge_wit (s : St) : s.wit.length ≤ L0 s := by
  have h1 : s.wit.length ≤ max s.wit.length s.aux.length := Nat.le_max_left _ _
  have h : s.wit.length ≤ ML s := Nat.le_trans h1 (Nat.le_max_right _ _)
  show s.wit.length ≤ ML s + s.read + s.wread
  omega

theorem L0_ge_aux (s : St) : s.aux.length ≤ L0 s := by
  have h1 : s.aux.length ≤ max s.wit.length s.aux.length := Nat.le_max_right _ _
  have h : s.aux.length ≤ ML s := Nat.le_trans h1 (Nat.le_max_right _ _)
  show s.aux.length ≤ ML s + s.read + s.wread
  omega

theorem L0_ge_read (s : St) : s.read ≤ L0 s := by
  show s.read ≤ ML s + s.read + s.wread
  omega

theorem L0_ge_wread (s : St) : s.wread ≤ L0 s := by
  show s.wread ≤ ML s + s.read + s.wread
  omega

/-- Toda cota `Bound` evaluada en `s` está acotada por `L0 s`. -/
theorem bound_val_le_L0 (b : Bound) (s : St) : Bound.val b s ≤ L0 s := by
  cases b with
  | inputLen => exact L0_ge_input s
  | auxLen => exact L0_ge_aux s
  | readPos => exact L0_ge_read s

/-- Cada operación elemental aumenta `L0` a lo sumo en 2. -/
theorem L0_execOp_le (o : Op) (s : St) : L0 (execOp o s) ≤ L0 s + 2 := by
  cases o <;> simp [execOp, L0, ML, List.length_tail] <;> omega

/-! ## Crecimiento de `L0` a lo largo de la ejecución -/

/-- El coste de iteraciones se parte: `iterCost (j + m) = iterCost j + iterCost m`. -/
theorem iterCost_add (j m : Nat) (f : St → St) (c : St → Nat) (s : St) :
    iterCost (j + m) f c s = iterCost j f c s + iterCost m f c (iter j f s) := by
  induction j generalizing s with
  | zero =>
      show iterCost (0 + m) f c s = iterCost 0 f c s + iterCost m f c (iter 0 f s)
      rw [Nat.zero_add]
      show iterCost m f c s = 0 + iterCost m f c s
      omega
  | succ i ih =>
      have hstep : iterCost (i + 1 + m) f c s = c s + iterCost (i + m) f c (f s) := by
        have h : i + 1 + m = (i + m) + 1 := by omega
        rw [h]
        rfl
      rw [hstep]
      show c s + iterCost (i + m) f c (f s)
        = (c s + iterCost i f c (f s)) + iterCost m f c (iter (i + 1) f s)
      rw [ih (f s)]
      show c s + (iterCost i f c (f s) + iterCost m f c (iter i f (f s)))
        = c s + iterCost i f c (f s) + iterCost m f c (iter i f (f s))
      omega

/-- El coste de las iteraciones crece con el número de iteraciones. -/
theorem iterCost_mono_le (j k : Nat) (h : j ≤ k) (f : St → St) (c : St → Nat) (s : St) :
    iterCost j f c s ≤ iterCost k f c s := by
  have hk : k = j + (k - j) := by omega
  rw [hk, iterCost_add]
  omega

/-- Crecimiento de `L0` a lo largo de iteraciones (factor 2 por paso de coste). -/
theorem L0_iter_le (f : St → St) (c : St → Nat)
    (hf : ∀ t, L0 (f t) ≤ L0 t + 2 * c t) :
    (k : Nat) → (s : St) → L0 (iter k f s) ≤ L0 s + 2 * iterCost k f c s
  | 0, s => by
      show L0 s ≤ L0 s + 2 * 0
      omega
  | k + 1, s => by
      have h1 : L0 (iter k f (f s)) ≤ L0 (f s) + 2 * iterCost k f c (f s) :=
        L0_iter_le f c hf k (f s)
      have h2 : L0 (f s) ≤ L0 s + 2 * c s := hf s
      show L0 (iter k f (f s)) ≤ L0 s + 2 * (c s + iterCost k f c (f s))
      omega

/-- **`L0` al final de la ejecución**: `L0 (run p s) ≤ L0 s + 2 * cost p s`. -/
theorem L0_run_le : (p : Prog) → (s : St) → L0 (Prog.run p s) ≤ L0 s + 2 * Prog.cost p s
  | Prog.act o, s => L0_execOp_le o s
  | Prog.seq p q, s => by
      have h1 := L0_run_le p s
      have h2 := L0_run_le q (Prog.run p s)
      show L0 (Prog.run q (Prog.run p s))
        ≤ L0 s + 2 * (Prog.cost p s + Prog.cost q (Prog.run p s))
      omega
  | Prog.ift c p q, s => by
      show L0 (if c.eval s then Prog.run p s else Prog.run q s)
        ≤ L0 s + 2 * (1 + (if c.eval s then Prog.cost p s else Prog.cost q s))
      by_cases h : c.eval s = true
      · rw [if_pos h, if_pos h]
        have := L0_run_le p s
        omega
      · have h' : c.eval s = false := by
          cases hh : c.eval s <;> simp_all
        rw [if_neg (by simp [h']), if_neg (by simp [h'])]
        have := L0_run_le q s
        omega
  | Prog.rep n p, s => by
      have hf : ∀ t, L0 (Prog.run p t) ≤ L0 t + 2 * Prog.cost p t := fun t => L0_run_le p t
      show L0 (iter n (Prog.run p) s) ≤ L0 s + 2 * iterCost n (Prog.run p) (Prog.cost p) s
      exact L0_iter_le (Prog.run p) (Prog.cost p) hf n s
  | Prog.repN b p, s => by
      have hf : ∀ t, L0 (Prog.run p t) ≤ L0 t + 2 * Prog.cost p t := fun t => L0_run_le p t
      show L0 (iter (Bound.val b s) (Prog.run p) s)
        ≤ L0 s + 2 * iterCost (Bound.val b s) (Prog.run p) (Prog.cost p) s
      exact L0_iter_le (Prog.run p) (Prog.cost p) hf (Bound.val b s) s

/-! ## La máquina de pasos elementales -/

/-- Marco de control: ejecutar un programa o repetir un programa un número fijo de veces. -/
inductive Frame where
  | exec : Prog → Frame
  | loop : Nat → Prog → Frame

/-- Un paso de la máquina. Devuelve `(pila, estado, coste)`; el coste es 1 en las
operaciones elementales y en las decisiones de bifurcación, y 0 en los desplegados
estructurales. -/
def mstep (fr : List Frame) (s : St) : List Frame × St × Nat :=
  match fr with
  | [] => ([], s, 0)
  | Frame.exec p :: rest =>
      match p with
      | Prog.act o => (rest, execOp o s, 1)
      | Prog.seq p q => (Frame.exec p :: Frame.exec q :: rest, s, 0)
      | Prog.ift c p q =>
          (if c.eval s then Frame.exec p :: rest else Frame.exec q :: rest, s, 1)
      | Prog.rep n p => (Frame.loop n p :: rest, s, 0)
      | Prog.repN b p => (Frame.loop (Bound.val b s) p :: rest, s, 0)
  | Frame.loop 0 _ :: rest => (rest, s, 0)
  | Frame.loop (k + 1) p :: rest => (Frame.exec p :: Frame.loop k p :: rest, s, 0)

/-! ## Alcanzabilidad -/

/-- `Reach fr s n fr' s'`: en `n` pasos se pasa de `(fr, s)` a `(fr', s')`. -/
inductive Reach : List Frame → St → Nat → List Frame → St → Prop
  | zero (fr : List Frame) (s : St) : Reach fr s 0 fr s
  | step {fr : List Frame} {s : St} {n : Nat} {fr' : List Frame} {s' : St}
      {fr1 : List Frame} {s1 : St} :
      (mstep fr s).1 = fr1 → (mstep fr s).2.1 = s1 →
      Reach fr1 s1 n fr' s' → Reach fr s (n + 1) fr' s'

theorem Reach.trans {fr1 s1 fr2 s2 n₁}
    (h1 : Reach fr1 s1 n₁ fr2 s2) :
    ∀ {fr3 s3 n₂}, Reach fr2 s2 n₂ fr3 s3 → Reach fr1 s1 (n₁ + n₂) fr3 s3 := by
  induction h1 with
  | zero =>
      intro fr3 s3 n₂ h2
      show Reach _ _ (0 + n₂) _ _
      rw [Nat.zero_add]
      exact h2
  | step hm1 hm2 h ih =>
      intro fr3 s3 n₂ h2
      rw [Nat.add_right_comm]
      exact Reach.step hm1 hm2 (ih h2)

/-- Un paso conduce a `Reach` de longitud 1. -/
theorem reach_one {fr : List Frame} {s : St} {fr1 : List Frame} {s1 : St}
    (h1 : (mstep fr s).1 = fr1) (h2 : (mstep fr s).2.1 = s1) :
    Reach fr s 1 fr1 s1 :=
  Reach.step h1 h2 (Reach.zero fr1 s1)

/-! ## Cota de pasos -/

/-- Cota de pasos de un programa: cada operación cuesta al menos un paso, cada bucle añade
su número de iteraciones y de ellas cada una puede costar hasta `L`. -/
def stepBound : Prog → Nat → Nat
  | Prog.act _, _ => 1
  | Prog.seq p q, L => stepBound p L + stepBound q L + 1
  | Prog.ift _ p q, L => 1 + stepBound p L + stepBound q L
  | Prog.rep n p, L => 1 + (n + 1) + (n + 1) * stepBound p L
  | Prog.repN _ p, L => 1 + (L + 1) + (L + 1) * stepBound p L

/-! ## Teorema de alcance -/

/-- Enunciado de alcance para `exec p :: rest`. -/
def ExecReach (p : Prog) : Prop :=
  ∀ (rest : List Frame) (s : St) (L : Nat),
    L0 s + 2 * Prog.cost p s ≤ L →
    ∃ n, n ≤ stepBound p L ∧ Reach (Frame.exec p :: rest) s n rest (Prog.run p s)

/-- Enunciado de alcance para `loop k p :: rest`: `1 + k` pasos de bucle más `k` ejecuciones
de `p`, cada una acotada por `stepBound p L`. -/
def LoopReach (p : Prog) : Prop :=
  ∀ (k : Nat) (rest : List Frame) (s : St) (L : Nat),
    L0 s + 2 * iterCost k (Prog.run p) (Prog.cost p) s ≤ L →
    ∃ n, n ≤ 1 + k + k * stepBound p L
      ∧ Reach (Frame.loop k p :: rest) s n rest (iter k (Prog.run p) s)

/-- Base del bucle: `loop 0 p :: rest` hace un único paso. -/
theorem reach_loop_zero (p : Prog) : ∀ rest s L,
    L0 s + 2 * iterCost 0 (Prog.run p) (Prog.cost p) s ≤ L →
    ∃ n, n ≤ 1 + 0 + 0 * stepBound p L
      ∧ Reach (Frame.loop 0 p :: rest) s n rest (iter 0 (Prog.run p) s) := by
  intro rest s L _
  refine ⟨1, ?_, ?_⟩
  · have hzero : 0 * stepBound p L = 0 := Nat.zero_mul _
    omega
  · show Reach (Frame.loop 0 p :: rest) s 1 rest s
    exact reach_one rfl rfl

/-- Paso del bucle: de `loop k p` a `loop (k+1) p`. -/
theorem reach_loop_succ (p : Prog) (hE : ExecReach p) {k : Nat}
    (ih : ∀ rest s L, L0 s + 2 * iterCost k (Prog.run p) (Prog.cost p) s ≤ L →
      ∃ n, n ≤ 1 + k + k * stepBound p L
        ∧ Reach (Frame.loop k p :: rest) s n rest (iter k (Prog.run p) s))
    (rest : List Frame) (s : St) (L : Nat)
    (hL : L0 s + 2 * iterCost (k + 1) (Prog.run p) (Prog.cost p) s ≤ L) :
    ∃ n, n ≤ 1 + (k + 1) + (k + 1) * stepBound p L
      ∧ Reach (Frame.loop (k + 1) p :: rest) s n rest (iter (k + 1) (Prog.run p) s) := by
  have hL' : L0 s + 2 * (Prog.cost p s
      + iterCost k (Prog.run p) (Prog.cost p) (Prog.run p s)) ≤ L := hL
  have hstep : Reach (Frame.loop (k + 1) p :: rest) s 1
      (Frame.exec p :: Frame.loop k p :: rest) s :=
    reach_one (fr := Frame.loop (k + 1) p :: rest) rfl rfl
  have hcostL : L0 s + 2 * Prog.cost p s ≤ L := by omega
  obtain ⟨n₁, hn₁, hR₁⟩ := hE (Frame.loop k p :: rest) s L hcostL
  have hhyp : L0 (Prog.run p s)
      + 2 * iterCost k (Prog.run p) (Prog.cost p) (Prog.run p s) ≤ L := by
    have h1 : L0 (Prog.run p s) ≤ L0 s + 2 * Prog.cost p s := L0_run_le p s
    omega
  obtain ⟨n₂, hn₂, hR₂⟩ := ih rest (Prog.run p s) L hhyp
  refine ⟨1 + (n₁ + n₂), ?_, ?_⟩
  · have h3 : (k + 1) * stepBound p L = k * stepBound p L + stepBound p L := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · show Reach (Frame.loop (k + 1) p :: rest) s (1 + (n₁ + n₂)) rest
      (iter k (Prog.run p) (Prog.run p s))
    exact Reach.trans hstep (Reach.trans hR₁ hR₂)

/-- **Alcance de todo programa**: `exec p` y `loop k p` se ejecutan en la máquina de
pasos elementales. -/
theorem reach_all : (p : Prog) → ExecReach p ∧ LoopReach p
  | Prog.act o => by
      have hE : ExecReach (Prog.act o) := by
        intro rest s L _
        refine ⟨1, ?_, ?_⟩
        · show 1 ≤ 1
          exact Nat.le_refl 1
        · exact reach_one (fr := Frame.exec (Prog.act o) :: rest) rfl rfl
      refine ⟨hE, ?_⟩
      intro k
      induction k with
      | zero => exact reach_loop_zero (Prog.act o)
      | succ j ih => exact reach_loop_succ (Prog.act o) hE ih
  | Prog.seq p q => by
      obtain ⟨hpE, hpL⟩ := reach_all p
      obtain ⟨hqE, hqL⟩ := reach_all q
      have hE : ExecReach (Prog.seq p q) := by
        intro rest s L hL
        have hL' : L0 s + 2 * (Prog.cost p s + Prog.cost q (Prog.run p s)) ≤ L := hL
        have hstep : Reach (Frame.exec (Prog.seq p q) :: rest) s 1
            (Frame.exec p :: Frame.exec q :: rest) s :=
          reach_one (fr := Frame.exec (Prog.seq p q) :: rest) rfl rfl
        have h1 : L0 s + 2 * Prog.cost p s ≤ L := by omega
        obtain ⟨n₁, hn₁, hR₁⟩ := hpE (Frame.exec q :: rest) s L h1
        have h2 : L0 (Prog.run p s) + 2 * Prog.cost q (Prog.run p s) ≤ L := by
          have hA : L0 (Prog.run p s) ≤ L0 s + 2 * Prog.cost p s := L0_run_le p s
          omega
        obtain ⟨n₂, hn₂, hR₂⟩ := hqE rest (Prog.run p s) L h2
        refine ⟨1 + (n₁ + n₂), ?_, ?_⟩
        · show 1 + (n₁ + n₂) ≤ stepBound p L + stepBound q L + 1
          omega
        · show Reach (Frame.exec (Prog.seq p q) :: rest) s (1 + (n₁ + n₂)) rest
            (Prog.run q (Prog.run p s))
          exact Reach.trans hstep (Reach.trans hR₁ hR₂)
      refine ⟨hE, ?_⟩
      exact fun k => by
        induction k with
        | zero => exact reach_loop_zero (Prog.seq p q)
        | succ j ih => exact reach_loop_succ (Prog.seq p q) hE ih
  | Prog.ift c p q => by
      obtain ⟨hpE, hpL⟩ := reach_all p
      obtain ⟨hqE, hqL⟩ := reach_all q
      have hE : ExecReach (Prog.ift c p q) := by
        intro rest s L hL
        have hL' : L0 s + 2 * (1 + (if c.eval s then Prog.cost p s else Prog.cost q s)) ≤ L := hL
        by_cases hb : c.eval s = true
        · have hstep : Reach (Frame.exec (Prog.ift c p q) :: rest) s 1 (Frame.exec p :: rest) s :=
            reach_one (fr := Frame.exec (Prog.ift c p q) :: rest)
              (by simp [mstep, hb]) rfl
          have h1 : L0 s + 2 * Prog.cost p s ≤ L := by
            rw [if_pos hb] at hL'
            omega
          obtain ⟨n₁, hn₁, hR₁⟩ := hpE rest s L h1
          refine ⟨1 + n₁, ?_, ?_⟩
          · show 1 + n₁ ≤ 1 + stepBound p L + stepBound q L
            omega
          · show Reach (Frame.exec (Prog.ift c p q) :: rest) s (1 + n₁) rest
              (if c.eval s then Prog.run p s else Prog.run q s)
            rw [if_pos hb]
            exact Reach.trans hstep hR₁
        · have hbf : c.eval s = false := by
            cases hh : c.eval s <;> simp_all
          have hstep : Reach (Frame.exec (Prog.ift c p q) :: rest) s 1 (Frame.exec q :: rest) s :=
            reach_one (fr := Frame.exec (Prog.ift c p q) :: rest)
              (by simp [mstep, hbf]) rfl
          have h1 : L0 s + 2 * Prog.cost q s ≤ L := by
            rw [if_neg (by simp [hbf])] at hL'
            omega
          obtain ⟨n₁, hn₁, hR₁⟩ := hqE rest s L h1
          refine ⟨1 + n₁, ?_, ?_⟩
          · show 1 + n₁ ≤ 1 + stepBound p L + stepBound q L
            omega
          · show Reach (Frame.exec (Prog.ift c p q) :: rest) s (1 + n₁) rest
              (if c.eval s then Prog.run p s else Prog.run q s)
            rw [if_neg (by simp [hbf])]
            exact Reach.trans hstep hR₁
      refine ⟨hE, ?_⟩
      exact fun k => by
        induction k with
        | zero => exact reach_loop_zero (Prog.ift c p q)
        | succ j ih => exact reach_loop_succ (Prog.ift c p q) hE ih
  | Prog.rep n p => by
      obtain ⟨hpE, hpL⟩ := reach_all p
      have hE : ExecReach (Prog.rep n p) := by
        intro rest s L hL
        have hstep : Reach (Frame.exec (Prog.rep n p) :: rest) s 1
            (Frame.loop n p :: rest) s :=
          reach_one (fr := Frame.exec (Prog.rep n p) :: rest) rfl rfl
        obtain ⟨n₁, hn₁, hR₁⟩ := hpL n rest s L hL
        refine ⟨1 + n₁, ?_, ?_⟩
        · show 1 + n₁ ≤ 1 + (n + 1) + (n + 1) * stepBound p L
          have hmul : (n + 1) * stepBound p L
              = n * stepBound p L + stepBound p L := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · show Reach (Frame.exec (Prog.rep n p) :: rest) s (1 + n₁) rest
            (iter n (Prog.run p) s)
          exact Reach.trans hstep hR₁
      refine ⟨hE, ?_⟩
      exact fun k => by
        induction k with
        | zero => exact reach_loop_zero (Prog.rep n p)
        | succ j ih => exact reach_loop_succ (Prog.rep n p) hE ih
  | Prog.repN b p => by
      obtain ⟨hpE, hpL⟩ := reach_all p
      have hE : ExecReach (Prog.repN b p) := by
        intro rest s L hL
        have hstep : Reach (Frame.exec (Prog.repN b p) :: rest) s 1
            (Frame.loop (Bound.val b s) p :: rest) s :=
          reach_one (fr := Frame.exec (Prog.repN b p) :: rest) rfl rfl
        obtain ⟨n₁, hn₁, hR₁⟩ := hpL (Bound.val b s) rest s L hL
        refine ⟨1 + n₁, ?_, ?_⟩
        · show 1 + n₁ ≤ 1 + (L + 1) + (L + 1) * stepBound p L
          have hkL : Bound.val b s ≤ L := by
            have hb := bound_val_le_L0 b s
            have h0 : L0 s + 2 * iterCost (Bound.val b s) (Prog.run p) (Prog.cost p) s ≤ L := hL
            omega
          have hmul : Bound.val b s * stepBound p L ≤ L * stepBound p L :=
            Nat.mul_le_mul_right _ hkL
          have hexp : (L + 1) * stepBound p L
              = L * stepBound p L + stepBound p L := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · show Reach (Frame.exec (Prog.repN b p) :: rest) s (1 + n₁) rest
            (iter (Bound.val b s) (Prog.run p) s)
          exact Reach.trans hstep hR₁
      refine ⟨hE, ?_⟩
      exact fun k => by
        induction k with
        | zero => exact reach_loop_zero (Prog.repN b p)
        | succ j ih => exact reach_loop_succ (Prog.repN b p) hE ih

/-! ## Corolarios -/

/-- **Alcance de `exec`**: desde `[Frame.exec p]` se alcanza `[]` con el estado
`Prog.run p s`, en a lo sumo `stepBound p L` pasos, si `L0 s + 2 * Prog.cost p s ≤ L`. -/
theorem reach_exec (p : Prog) (s : St) (L : Nat) (hL : L0 s + 2 * Prog.cost p s ≤ L) :
    ∃ n, n ≤ stepBound p L ∧ Reach [Frame.exec p] s n [] (Prog.run p s) :=
  (reach_all p).1 [] s L hL

end Riveros.Cx
