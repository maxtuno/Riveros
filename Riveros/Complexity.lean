import Init

/-!
# Un modelo de computación para los teoremas de complejidad

Objetivo: disponer del vocabulario de complejidad (máquinas, tiempo, reducciones,
NP/coNP) para poder **enunciar y verificar** los teoremas condicionales del corpus
(Teo 7.4 COVERTRACE, Teo 7.2 normalización, «`R ⊆ U(F)` es coNP-completo»,
«`χ⊔ = min` de DF-CNFs»).

## El modelo

- Estados `St`: `input : Word` (sólo lectura), `read : Nat` (cursor), `aux : Word`
  (cinta de trabajo), `out : Bool` (registro de salida).
- **Operaciones elementales** `Op`: conjunto finito y cerrado (ninguna operación
  arbitraria: así las cotas de tiempo no son vacuas). Cada una cuesta un paso.
- Programas `Prog`: `act` (una operación), `seq`, `ift` (condición sobre el estado),
  `rep` (repetición fija) y `repN g` (repetición acotada por `g : St → Nat` evaluada al
  entrar). `run` y `cost` son recursiones estructurales sobre el árbol del programa; el
  coste es el número de operaciones elementales ejecutadas.
- Clases: `DecidesInTime p L b`, `InP`, `InNP` (verificador con testigo `w`),
  `InCoNP`; cotas monótonas (`Monotone b`) para poder encadenarlas.
- Reducciones: `IsPolyComputable`, `PolyReduces`, `NPHard`, `InNPComplete`.

Contenido:

- `iter_succ`, **`iterCost_le`**: el coste de `n` iteraciones con coste `≤ d` es `≤ n·d`.
- **`InP_subset_InNP`** (`P ⊆ NP`) y **`InP_subset_InCoNP`** (`P ⊆ coNP`).
- **`containsTrue_decides`**: ejemplo no vacuo — un programa con `repN` decide «existe un
  bit 1 en la entrada» en tiempo `n`, de modo que el lenguaje está en `P`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-- Palabra sobre el alfabeto binario. -/
abbrev Word := List Bool

/-- Estado de la máquina.

Registros: `input` (entrada, sólo lectura, cursor `read`), `wit` (testigo, sólo lectura,
cursor `wread`), `aux` (cinta de trabajo, pila), `out` y `flag` (dos registros
booleanos de control). El testigo se añadió en la ronda 14 para poder escribir
verificadores NP (que leen instancia y testigo a la vez). -/
structure St where
  input : Word
  read : Nat
  wit : Word
  wread : Nat
  aux : Word
  out : Bool
  flag : Bool
  acc : Bool
  deriving DecidableEq, Repr

/-- Estado inicial con entrada `x` y testigo `w` (cintas de trabajo vacías). -/
def initSt (x w : Word) : St :=
  { input := x, read := 0, wit := w, wread := 0, aux := [], out := false, flag := false,
    acc := false }

/-! ## Operaciones elementales y condiciones -/

/-- Operaciones elementales (conjunto finito; cada una cuesta un paso). -/
inductive Op where
  | push (b : Bool)
  | pop
  | clearAux
  | next
  | reset
  | readBitToOut
  | readBitPush
  | readBitNext
  | orReadNext
  | outTrue
  | outFalse
  | flipOut
  | swapInAux
  | auxHeadToOut
  | inputToAux
  -- ronda 14: testigo y bandera
  | witNext
  | resetW
  | clearWit
  | witBitToFlag
  | readBitToFlag
  | flagTrue
  | flagFalse
  -- ronda 15: acumulador de cláusula
  | accFalse
  | orAccWitBit
  | orAccNotWitBit
  | andOutAcc
  -- ronda 20: transporte del resultado en el testigo y conjunción con la bandera
  | witPrependOut   -- `wit := out :: wit`, `wread := 0`
  | outAndFlag      -- `out := out && flag`

def execOp : Op → St → St
  | Op.push b, s => { s with aux := b :: s.aux }
  | Op.pop, s => { s with aux := s.aux.tail }
  | Op.clearAux, s => { s with aux := [] }
  | Op.next, s => { s with read := s.read + 1 }
  | Op.reset, s => { s with read := 0 }
  | Op.readBitToOut, s => { s with out := s.input.getD s.read false }
  | Op.readBitPush, s => { s with aux := s.input.getD s.read false :: s.aux }
  | Op.readBitNext, s =>
      { s with aux := s.input.getD s.read false :: s.aux, read := s.read + 1 }
  | Op.orReadNext, s =>
      { s with out := (s.out || s.input.getD s.read false), read := s.read + 1 }
  | Op.outTrue, s => { s with out := true }
  | Op.outFalse, s => { s with out := false }
  | Op.flipOut, s => { s with out := !s.out }
  | Op.swapInAux, s => { s with input := s.aux, aux := s.input }
  | Op.auxHeadToOut, s => { s with out := s.aux.getD 0 false }
  | Op.inputToAux, s => { s with aux := s.input }
  | Op.witNext, s => { s with wread := s.wread + 1 }
  | Op.resetW, s => { s with wread := 0 }
  | Op.clearWit, s => { s with wit := [], wread := 0 }
  | Op.witBitToFlag, s => { s with flag := s.wit.getD s.wread false }
  | Op.readBitToFlag, s => { s with flag := s.input.getD s.read false }
  | Op.flagTrue, s => { s with flag := true }
  | Op.flagFalse, s => { s with flag := false }
  | Op.accFalse, s => { s with acc := false }
  | Op.orAccWitBit, s => { s with acc := (s.acc || s.wit.getD s.wread false) }
  | Op.orAccNotWitBit, s => { s with acc := (s.acc || !(s.wit.getD s.wread false)) }
  | Op.andOutAcc, s => { s with out := (s.out && s.acc) }
  | Op.witPrependOut, s => { s with wit := s.out :: s.wit, wread := 0 }
  | Op.outAndFlag, s => { s with out := (s.out && s.flag) }

/-- Condiciones sobre el estado. -/
inductive Cond where
  | outIs (b : Bool)
  | readLt (i : Nat)
  | auxEmpty
  | flagIs (b : Bool)
  | readEnd
  | accIs (b : Bool)

def Cond.eval : Cond → St → Bool
  | Cond.outIs b, s => s.out == b
  | Cond.readLt i, s => decide (s.read < i)
  | Cond.auxEmpty, s => s.aux.isEmpty
  | Cond.flagIs b, s => s.flag == b
  | Cond.readEnd, s => decide (s.input.length ≤ s.read)
  | Cond.accIs (b : Bool), s => s.acc == b

/-! ## Programas, semántica y coste -/

/-- Cotas permitidas para `repN`: **sólo** funciones de longitud del estado (un conjunto
finito y cerrado). Es deliberado: si se admitiera un `St → Nat` arbitrario, el programa
podría calcular gratis una función arbitraria y las cotas de tiempo serían vacuas. -/
inductive Bound where
  | inputLen   -- |input|
  | auxLen     -- |aux|
  | readPos    -- read

def Bound.val : Bound → St → Nat
  | Bound.inputLen, s => s.input.length
  | Bound.auxLen, s => s.aux.length
  | Bound.readPos, s => s.read

/-- Programa: operación elemental, composición, bifurcación, repetición fija y
repetición acotada por una cota de longitud. -/
inductive Prog where
  | act : Op → Prog
  | seq : Prog → Prog → Prog
  | ift : Cond → Prog → Prog → Prog
  | rep : Nat → Prog → Prog
  | repN : Bound → Prog → Prog

/-- Iteración de una función de estado `n` veces. -/
def iter : Nat → (St → St) → St → St
  | 0, _, s => s
  | k + 1, f, s => iter k f (f s)

/-- Coste acumulado de `n` iteraciones. -/
def iterCost : Nat → (St → St) → (St → Nat) → St → Nat
  | 0, _, _, _ => 0
  | k + 1, f, c, s => c s + iterCost k f c (f s)

/-- Semántica (recursión estructural sobre el árbol del programa). -/
def Prog.run : Prog → St → St
  | Prog.act o, s => execOp o s
  | Prog.seq p q, s => q.run (p.run s)
  | Prog.ift c p q, s => if c.eval s then p.run s else q.run s
  | Prog.rep n p, s => iter n p.run s
  | Prog.repN b p, s => iter (Bound.val b s) p.run s

/-- Coste: número de operaciones elementales ejecutadas. -/
def Prog.cost : Prog → St → Nat
  | Prog.act _, _ => 1
  | Prog.seq p q, s => p.cost s + q.cost (p.run s)
  | Prog.ift c p q, s => 1 + (if c.eval s then p.cost s else q.cost s)
  | Prog.rep n p, s => iterCost n p.run p.cost s
  | Prog.repN b p, s => iterCost (Bound.val b s) p.run p.cost s

/-! ## Lemas de coste -/

theorem iter_comm (n : Nat) (f : St → St) (s : St) :
    iter n f (f s) = f (iter n f s) := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
      show iter k f (f (f s)) = f (iter k f (f s))
      exact ih (f s)

theorem iter_succ (k : Nat) (f : St → St) (s : St) :
    iter (k + 1) f s = f (iter k f s) := by
  have h := iter_comm k f s
  rw [← h]
  rfl

/-- El coste de `n` iteraciones de un programa con coste `≤ d` es `≤ n·d`. -/
theorem iterCost_le : (n : Nat) → (f : St → St) → (c : St → Nat) → (d : Nat) →
    (∀ t, c t ≤ d) → (s : St) → iterCost n f c s ≤ n * d
  | 0, _, _, _, _, _ => Nat.zero_le _
  | k + 1, f, c, d, h, s => by
      show c s + iterCost k f c (f s) ≤ (k + 1) * d
      have h1 : c s ≤ d := h s
      have h2 : iterCost k f c (f s) ≤ k * d := iterCost_le k f c d h (f s)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-! ## Clases de complejidad -/

/-- Cota monótona. -/
def Monotone (b : Nat → Nat) : Prop := ∀ n m : Nat, n ≤ m → b n ≤ b m

theorem Monotone.add_const {b : Nat → Nat} {c : Nat} (h : Monotone b) :
    Monotone (fun n => b n + c) :=
  fun n m hnm => Nat.add_le_add_right (h n m hnm) c

/-- `p` decide `L` en tiempo `b`: con cualquier testigo `aux`, la salida vale `true`
exactamente cuando `L x` y el coste no excede `b |x|`. -/
def DecidesInTime (p : Prog) (L : Word → Prop) (b : Nat → Nat) : Prop :=
  ∀ (x aux : Word),
    ((Prog.run p (initSt x aux)).out = true ↔ L x)
      ∧ Prog.cost p (initSt x aux) ≤ b x.length

/-- Clase P. -/
def InP (L : Word → Prop) : Prop :=
  ∃ (p : Prog) (b : Nat → Nat), Monotone b ∧ DecidesInTime p L b

/-- Clase NP: verificador con **cota de testigo** `bw` y **cota de tiempo** `bc`.
`L x` sii existe un testigo `w` de longitud `≤ bw |x|` que hace aceptar al verificador, y
el coste de verificar **cualquier** testigo es `≤ bc (|x| + |w|)`.

Las dos cotas se mantienen separadas a propósito: la de testigo decide qué testigos
cuentan para la corrección (completitud) y la de tiempo —que rige para todo testigo— es
la que se encadena en las composiciones. -/
def InNP (L : Word → Prop) : Prop :=
  ∃ (p : Prog) (bw bc : Nat → Nat), Monotone bw ∧ Monotone bc ∧
    (∀ x : Word, L x ↔ ∃ w : Word,
        (Prog.run p (initSt x w)).out = true ∧ w.length ≤ bw x.length)
    ∧ (∀ x w : Word, Prog.cost p (initSt x w) ≤ bc (x.length + w.length))

/-- Clase coNP. -/
def InCoNP (L : Word → Prop) : Prop := InNP (fun x => ¬ L x)

/-- `f` es computable en tiempo polinómico: hay un programa que, desde cualquier estado
con entrada `x` y testigo arbitrario `w`, deja `f x` en `aux`, **conserva el testigo** y
tarda `≤ b |x|`; además `|f x| ≤ b |x|`. -/
def IsPolyComputable (f : Word → Word) : Prop :=
  ∃ (b : Nat → Nat), Monotone b ∧ ∃ p : Prog, ∀ (x w : Word),
    (Prog.run p (initSt x w)).aux = f x
      ∧ (Prog.run p (initSt x w)).wit = w
      ∧ (f x).length ≤ b x.length
      ∧ Prog.cost p (initSt x w) ≤ b x.length

def PolyReduces (L₁ L₂ : Word → Prop) : Prop :=
  ∃ f : Word → Word, IsPolyComputable f ∧ ∀ x, L₁ x ↔ L₂ (f x)

def NPHard (A : Word → Prop) : Prop := ∀ L : Word → Prop, InNP L → PolyReduces L A

def InNPComplete (A : Word → Prop) : Prop := InNP A ∧ NPHard A

/-! ## Propiedades de las reducciones -/

theorem monotone_le {b : Nat → Nat} (h : Monotone b) {n m : Nat} (hnm : n ≤ m) :
    b n ≤ b m := h n m hnm

/-- La identidad es computable en tiempo polinómico (`inputToAux`). -/
theorem isPolyComputable_id : IsPolyComputable (fun x => x) := by
  refine ⟨fun n => n + 1, fun n m h => Nat.add_le_add_right h 1,
    Prog.act Op.inputToAux, fun x w => ?_⟩
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show x.length ≤ x.length + 1
    omega
  · show 1 ≤ x.length + 1
    omega

/-- La función constante `[]` es computable en tiempo polinómico. -/
theorem isPolyComputable_nil : IsPolyComputable (fun _ => ([] : Word)) := by
  refine ⟨fun n => n + 1, fun n m h => Nat.add_le_add_right h 1,
    Prog.act Op.clearAux, fun x w => ?_⟩
  refine ⟨rfl, rfl, Nat.zero_le _, ?_⟩
  show 1 ≤ x.length + 1
  omega

/-- Programa de paso: tras él, con `s.aux = y`, el estado es exactamente `initSt y []`. -/
def prepProg : Prog :=
  Prog.seq (Prog.act Op.swapInAux)
    (Prog.seq (Prog.act Op.clearAux)
      (Prog.seq (Prog.act Op.reset)
        (Prog.seq (Prog.act Op.outFalse)
          (Prog.seq (Prog.act Op.clearWit)
            (Prog.seq (Prog.act Op.flagFalse) (Prog.act Op.accFalse))))))

theorem prepProg_run {s : St} {y : Word} (h : s.aux = y) :
    Prog.run prepProg s = initSt y [] := by
  have hst : ({ input := s.aux, read := 0, wit := [], wread := 0, aux := [], out := false, flag := false, acc := false } : St) = initSt y [] := by
    rw [h]
    rfl
  exact hst

theorem prepProg_cost (s : St) : Prog.cost prepProg s = 7 := rfl

/-- Programa de paso que **conserva el testigo**: con `s.aux = y`, deja el estado
`initSt y s.wit` (entrada `y`, mismo testigo, resto limpio). -/
def prepKeepWit : Prog :=
  Prog.seq (Prog.act Op.swapInAux)
    (Prog.seq (Prog.act Op.clearAux)
      (Prog.seq (Prog.act Op.reset)
        (Prog.seq (Prog.act Op.outFalse)
          (Prog.seq (Prog.act Op.resetW)
            (Prog.seq (Prog.act Op.flagFalse) (Prog.act Op.accFalse))))))

theorem prepKeepWit_run {s : St} {y : Word} (h : s.aux = y) :
    Prog.run prepKeepWit s = initSt y s.wit := by
  obtain ⟨inp, rd, wt, wr, ax, ou, fl, ac⟩ := s
  simp only at h
  subst h
  rfl

theorem prepKeepWit_cost (s : St) : Prog.cost prepKeepWit s = 7 := rfl

/-- Programa de reseteo: deja el estado en `initSt (input) []` (borra testigo, pila y
registros de control). -/
def resetProg : Prog :=
  Prog.seq (Prog.act Op.clearAux)
    (Prog.seq (Prog.act Op.clearWit)
      (Prog.seq (Prog.act Op.outFalse)
        (Prog.seq (Prog.act Op.flagFalse) (Prog.act Op.accFalse))))

theorem resetProg_run (x w : Word) :
    Prog.run resetProg (initSt x w) = initSt x [] := rfl

theorem resetProg_cost (s : St) : Prog.cost resetProg s = 5 := rfl

/-- **Composición** de funciones polinómicamente computables: `p₁` deja `f x` en `aux`;
después `prepKeepWit` normaliza el estado a `initSt (f x) w` (conservando el testigo) y
`p₂` deja `g (f x)` (coste 7). -/
theorem isPolyComputable_comp {f g : Word → Word}
    (hf : IsPolyComputable f) (hg : IsPolyComputable g) :
    IsPolyComputable (fun x => g (f x)) := by
  obtain ⟨b₁, hb₁, p₁, hp₁⟩ := hf
  obtain ⟨b₂, hb₂, p₂, hp₂⟩ := hg
  refine ⟨fun n => b₁ n + b₁ n + b₂ (b₁ n) + n + 9, ?_,
    Prog.seq p₁ (Prog.seq prepKeepWit p₂), ?_⟩
  · intro n m hnm
    dsimp only
    have h1 : b₁ n ≤ b₁ m := hb₁ n m hnm
    have h2 : b₂ (b₁ n) ≤ b₂ (b₁ m) := hb₂ _ _ h1
    omega
  · intro x w
    dsimp only
    obtain ⟨haux, hwit, hlen, hcost⟩ := hp₁ x w
    obtain ⟨haux2, hwit2, hlen2, hcost2⟩ := hp₂ (f x) w
    have hstep : Prog.run (Prog.seq prepKeepWit p₂) (Prog.run p₁ (initSt x w))
        = Prog.run p₂ (initSt (f x) w) := by
      show Prog.run p₂ (Prog.run prepKeepWit (Prog.run p₁ (initSt x w))) = _
      rw [prepKeepWit_run haux, hwit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (Prog.run (Prog.seq prepKeepWit p₂) (Prog.run p₁ (initSt x w))).aux = g (f x)
      rw [hstep]
      exact haux2
    · show (Prog.run (Prog.seq prepKeepWit p₂) (Prog.run p₁ (initSt x w))).wit = w
      rw [hstep]
      exact hwit2
    · have h1 : (g (f x)).length ≤ b₂ (f x).length := hlen2
      have h2 : b₂ (f x).length ≤ b₂ (b₁ x.length) := hb₂ _ _ hlen
      omega
    · show Prog.cost p₁ (initSt x w) + Prog.cost (Prog.seq prepKeepWit p₂)
          (Prog.run p₁ (initSt x w)) ≤ _
      have hc : Prog.cost (Prog.seq prepKeepWit p₂) (Prog.run p₁ (initSt x w))
          = 7 + Prog.cost p₂ (initSt (f x) w) := by
        show Prog.cost prepKeepWit (Prog.run p₁ (initSt x w))
            + Prog.cost p₂ (Prog.run prepKeepWit (Prog.run p₁ (initSt x w))) = _
        rw [prepKeepWit_cost, prepKeepWit_run haux, hwit]
      rw [hc]
      have hb : b₂ (f x).length ≤ b₂ (b₁ x.length) := hb₂ _ _ hlen
      have hc2 : Prog.cost p₂ (initSt (f x) w) ≤ b₂ (f x).length := hcost2
      omega

theorem polyReduces_refl (L : Word → Prop) : PolyReduces L L :=
  ⟨fun x => x, isPolyComputable_id, fun _ => Iff.rfl⟩

theorem polyReduces_trans {L₁ L₂ L₃ : Word → Prop}
    (h₁ : PolyReduces L₁ L₂) (h₂ : PolyReduces L₂ L₃) : PolyReduces L₁ L₃ := by
  obtain ⟨f, hf, hL₁₂⟩ := h₁
  obtain ⟨g, hg, hL₂₃⟩ := h₂
  exact ⟨fun x => g (f x), isPolyComputable_comp hf hg,
    fun x => (hL₁₂ x).trans (hL₂₃ (f x))⟩

/-- **Dureza se transporta por reducciones**: si `A` es NP-duro y `A ≤ B` entonces `B` es
NP-duro. -/
theorem NPHard_of_polyReduces {A B : Word → Prop}
    (hA : NPHard A) (hAB : PolyReduces A B) : NPHard B :=
  fun L hL => polyReduces_trans (hA L hL) hAB

/-! ## P ⊆ NP y P ⊆ coNP -/

/-- **`P ⊆ NP`**: el verificador resetea el estado y corre el decisor; el testigo se
ignora (el decisor no lo lee, y el coste no depende de él). -/
theorem InP_subset_InNP {L : Word → Prop} (h : InP L) : InNP L := by
  obtain ⟨p, b, hmono, hp⟩ := h
  refine ⟨Prog.seq resetProg p, b, fun n => b n + 6, hmono,
    hmono.add_const (c := 6), ?_, ?_⟩
  · intro x
    constructor
    · intro hL
      refine ⟨[], ?_, Nat.zero_le _⟩
      show (Prog.run p (initSt x [])).out = true
      exact (hp x []).1.mpr hL
    · rintro ⟨w, hw, _⟩
      have heq : Prog.run (Prog.seq resetProg p) (initSt x w)
          = Prog.run p (initSt x []) := rfl
      rw [heq] at hw
      exact (hp x []).1.mp hw
  · intro x w
    show Prog.cost resetProg (initSt x w)
        + Prog.cost p (Prog.run resetProg (initSt x w)) ≤ b (x.length + w.length) + 6
    have hc : Prog.cost resetProg (initSt x w) = 5 := rfl
    have hrun : Prog.run resetProg (initSt x w) = initSt x [] := rfl
    rw [hc, hrun]
    have h2 : Prog.cost p (initSt x []) ≤ b x.length := (hp x []).2
    have h3 : b x.length ≤ b (x.length + w.length) := hmono _ _ (Nat.le_add_right _ _)
    omega

/-- **`P ⊆ coNP`**: se compone el decisor con la inversión de la salida. -/
theorem InP_subset_InCoNP {L : Word → Prop} (h : InP L) : InCoNP L := by
  obtain ⟨p, b, hmono, hp⟩ := h
  refine ⟨Prog.seq resetProg (Prog.seq p (Prog.act Op.flipOut)),
    b, fun n => b n + 6, hmono, hmono.add_const (c := 6), ?_, ?_⟩
  · intro x
    -- la salida del programa compuesto es `!out(p)` sobre `initSt x []`
    have hout : ∀ w : Word,
        (Prog.run (Prog.seq resetProg (Prog.seq p (Prog.act Op.flipOut)))
          (initSt x w)).out = !(Prog.run p (initSt x [])).out := by
      intro w
      rfl
    have hiff : ((Prog.run (Prog.seq resetProg (Prog.seq p (Prog.act Op.flipOut)))
          (initSt x [])).out = true) ↔ ¬ L x := by
      rw [hout []]
      constructor
      · intro hb hL
        have h1 : (Prog.run p (initSt x [])).out = true := (hp x []).1.mpr hL
        rw [h1] at hb
        exact Bool.noConfusion hb
      · intro hnot
        cases hb : (Prog.run p (initSt x [])).out with
        | true => exact absurd ((hp x []).1.mp hb) hnot
        | false => rfl
    constructor
    · intro hnot
      refine ⟨[], ?_, Nat.zero_le _⟩
      exact hiff.mpr hnot
    · rintro ⟨w, hw, _⟩
      have heq : Prog.run (Prog.seq resetProg (Prog.seq p (Prog.act Op.flipOut)))
          (initSt x w) = Prog.run (Prog.seq resetProg (Prog.seq p (Prog.act Op.flipOut)))
            (initSt x []) := rfl
      rw [heq] at hw
      exact hiff.mp hw
  · intro x w
    show Prog.cost resetProg (initSt x w)
        + Prog.cost (Prog.seq p (Prog.act Op.flipOut)) (Prog.run resetProg (initSt x w))
        ≤ b (x.length + w.length) + 6
    have hc : Prog.cost resetProg (initSt x w) = 5 := rfl
    have hrun : Prog.run resetProg (initSt x w) = initSt x [] := rfl
    rw [hc, hrun]
    show 5 + (Prog.cost p (initSt x []) + 1) ≤ b (x.length + w.length) + 6
    have h2 : Prog.cost p (initSt x []) ≤ b x.length := (hp x []).2
    have h3 : b x.length ≤ b (x.length + w.length) := hmono _ _ (Nat.le_add_right _ _)
    omega

/-! ## Ejemplo no vacuo: «existe un bit 1 en la entrada» está en P -/

/-- Recorre la entrada acumulando el OR de sus bits en `out`. -/
def containsTrue : Prog :=
  Prog.repN Bound.inputLen (Prog.act Op.orReadNext)

/-- Estado tras `i` iteraciones de `orReadNext` desde `initSt x aux`. -/
def orState (x aux : Word) (i : Nat) : St :=
  iter i (Prog.run (Prog.act Op.orReadNext)) (initSt x aux)

theorem orState_succ (x aux : Word) (i : Nat) :
    orState x aux (i + 1) = execOp Op.orReadNext (orState x aux i) :=
  iter_succ i _ _

theorem orState_input (x aux : Word) : (i : Nat) → (orState x aux i).input = x
  | 0 => rfl
  | i + 1 => by
      rw [orState_succ]
      show (orState x aux i).input = x
      exact orState_input x aux i

theorem orState_read (x aux : Word) : (i : Nat) → (orState x aux i).read = i
  | 0 => rfl
  | i + 1 => by
      rw [orState_succ]
      show (orState x aux i).read + 1 = i + 1
      rw [orState_read x aux i]

theorem execOp_orReadNext_out (s : St) :
    (execOp Op.orReadNext s).out = (s.out || s.input.getD s.read false) := rfl

theorem orState_out (x aux : Word) : (i : Nat) →
    (orState x aux i).out = (List.range i).any (fun j => x.getD j false)
  | 0 => rfl
  | i + 1 => by
      rw [orState_succ, execOp_orReadNext_out, orState_out x aux i, orState_read x aux i,
        orState_input x aux i, List.range_succ, List.any_append]
      show ((List.range i).any (fun j => x.getD j false) || x.getD i false)
        = ((List.range i).any (fun j => x.getD j false) || [i].any (fun j => x.getD j false))
      rw [List.any_cons, List.any_nil]
      simp

/-- **Ejemplo**: `containsTrue` decide «existe un bit 1 en la entrada» en tiempo `n`. -/
theorem orState_wit (x aux : Word) : (i : Nat) → (orState x aux i).wit = aux
  | 0 => rfl
  | i + 1 => by
      rw [orState_succ]
      show (orState x aux i).wit = aux
      exact orState_wit x aux i

theorem containsTrue_decides :
    DecidesInTime containsTrue
      (fun x => ∃ i, i < x.length ∧ x.getD i false = true) (fun n => n) := by
  intro x aux
  refine ⟨?_, ?_⟩
  · show (orState x aux x.length).out = true
        ↔ ∃ i, i < x.length ∧ x.getD i false = true
    rw [orState_out x aux x.length, List.any_eq_true]
    constructor
    · rintro ⟨i, hi, hb⟩
      exact ⟨i, (List.mem_range.mp hi), hb⟩
    · rintro ⟨i, hi, hb⟩
      exact ⟨i, (List.mem_range.mpr hi), hb⟩
  · show iterCost x.length (Prog.run (Prog.act Op.orReadNext))
        (Prog.cost (Prog.act Op.orReadNext)) (initSt x aux) ≤ x.length
    have h := iterCost_le x.length (Prog.run (Prog.act Op.orReadNext))
      (Prog.cost (Prog.act Op.orReadNext)) 1 (fun _ => Nat.le_refl 1) (initSt x aux)
    have h1 : x.length * 1 = x.length := Nat.mul_one _
    omega

/-- Por tanto el lenguaje está en `P` (y, por `InP_subset_InNP`, en `NP`). -/
theorem containsTrue_inP :
    InP (fun x => ∃ i, i < x.length ∧ x.getD i false = true) :=
  ⟨containsTrue, fun n => n, fun _ _ h => h, containsTrue_decides⟩

theorem containsTrue_inNP :
    InNP (fun x => ∃ i, i < x.length ∧ x.getD i false = true) :=
  InP_subset_InNP containsTrue_inP

end Riveros.Cx
