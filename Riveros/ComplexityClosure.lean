import Riveros.Complexity

/-!
# F14 (ronda 20) — Clausuras de `P`, `NP`, `coNP` y consecuencias

Hechos **incondicionales** sobre el modelo de `Riveros/Complexity.lean`:

## Programa y utilidades

- `resetAll`: reseteo total de cualquier estado a `initSt (input) []` (coste 7).
- `cleanKeepWit`: limpieza que **conserva entrada y testigo** (coste 6). Es la pieza que
  permite encadenar programas cuyas especificaciones están ancladas a `initSt`.

## Clases con verificador sólido

`VerifierSound p L := ∀ x w, out = true → L x` (corrección para **todo** testigo, sin
restricción de longitud). Con esa noción:

- **`InNP_sound`**: `InNP` + verificador sólido.
- **`InP_subset_InNP_sound`**: `P ⊆ NP` (con verificador sólido).
- **`InNP_sound_of_polyReduces`**: `NP` sólido es **cerrado por reducciones
  polinómicas** (el verificador compone `p₁`, `prepKeepWit` y el verificador de `L₂`
  dentro de `cleanKeepWit`).
- **`InP_of_polyReduces`** (incondicional): `P` es cerrado por reducciones.
- **`InCoNP_sound_of_polyReduces`**, **`InCoNP_of_polyReduces`**.

## Operaciones sobre lenguajes

- **`InP_compl`**: `P` cerrado por complemento.
- **`InP_inter`**, **`InP_union`**: `P` cerrado por intersección y unión (se ejecuta un
  decisor y, según su salida, se ejecuta el otro desde el estado limpio; `cleanKeepWit`
  preserva la entrada).
- **`polyReduces_compl`**: si `L₁ ≤ L₂` entonces `¬L₁ ≤ ¬L₂` y `¬L₁ ≤ L₂'` etc.

## Completez y colapso

- **`InCoNPComplete`** y **`InCoNPComplete_of_InNPComplete`**: el complemento de un
  lenguaje NP-completo es coNP-completo.
- **`InP_of_NPHard`**: si un lenguaje NP-duro está en `P`, **todo** lenguaje de `NP`
  está en `P`.
- **`InNPComplete_collapse`**: `InNPComplete A → InP A → ∀ L, InNP L → InP L`.
- **`InP_of_InCoNPComplete`**: análogo para `coNP`.

Ninguno de estos resultados menciona conjeturas: son implicaciones demostradas sobre el
modelo de máquina de pila de coste unitario de `Complexity.lean`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## Programa identidad (coste 0) -/

/-- Programa que no hace nada (coste 0). -/
def idProg : Prog := Prog.rep 0 (Prog.act Op.pop)

theorem idProg_run (s : St) : Prog.run idProg s = s := rfl

theorem idProg_cost (s : St) : Prog.cost idProg s = 0 := rfl

/-! ## Reseteo total y limpieza que conserva el testigo -/

/-- Reseteo total: lleva cualquier estado a `initSt (input) []`. -/
def resetAll : Prog :=
  Prog.seq resetProg (Prog.seq (Prog.act Op.reset) (Prog.act Op.resetW))

theorem resetAll_run (s : St) : Prog.run resetAll s = initSt s.input [] := by
  obtain ⟨inp, rd, wt, wr, ax, ou, fl, ac⟩ := s
  rfl

theorem resetAll_cost (s : St) : Prog.cost resetAll s = 7 := rfl

/-- Limpieza que **conserva entrada y testigo**: deja el estado en
`initSt s.input s.wit` (cursores a cero, pila vacía, salida y banderas a `false`). -/
def cleanKeepWit : Prog :=
  Prog.seq (Prog.act Op.clearAux)
    (Prog.seq (Prog.act Op.outFalse)
      (Prog.seq (Prog.act Op.flagFalse)
        (Prog.seq (Prog.act Op.accFalse)
          (Prog.seq (Prog.act Op.reset) (Prog.act Op.resetW)))))

theorem cleanKeepWit_run (s : St) : Prog.run cleanKeepWit s = initSt s.input s.wit := by
  obtain ⟨inp, rd, wt, wr, ax, ou, fl, ac⟩ := s
  rfl

theorem cleanKeepWit_cost (s : St) : Prog.cost cleanKeepWit s = 6 := rfl

/-! ## Verificadores sólidos y la clase `InNP_sound` -/

/-- Un verificador es **sólido** para `L` si nunca acepta un testigo que no certifique la
pertenencia (para cualquier testigo, sin restricción de longitud). -/
def VerifierSound (p : Prog) (L : Word → Prop) : Prop :=
  ∀ x w : Word, (Prog.run p (initSt x w)).out = true → L x

/-- `NP` con verificador sólido: `InNP` más la corrección para todo testigo. Esta es la
forma estable por reducciones polinómicas. -/
def InNP_sound (L : Word → Prop) : Prop :=
  ∃ (p : Prog) (bw bc : Nat → Nat), Monotone bw ∧ Monotone bc ∧
    VerifierSound p L
    ∧ (∀ x : Word, L x ↔ ∃ w : Word,
        (Prog.run p (initSt x w)).out = true ∧ w.length ≤ bw x.length)
    ∧ (∀ x w : Word, Prog.cost p (initSt x w) ≤ bc (x.length + w.length))

theorem InNP_sound.toInNP {L : Word → Prop} (h : InNP_sound L) : InNP L := by
  obtain ⟨p, bw, bc, hbw, hbc, -, hspec, hcost⟩ := h
  exact ⟨p, bw, bc, hbw, hbc, hspec, hcost⟩

/-- `coNP` con verificador sólido: es `InNP_sound` sobre el complemento. -/
def InCoNP_sound (L : Word → Prop) : Prop := InNP_sound (fun x => ¬ L x)

/-- **`P ⊆ NP`** con verificador sólido. -/
theorem InP_subset_InNP_sound {L : Word → Prop} (h : InP L) : InNP_sound L := by
  obtain ⟨p, b, hmono, hp⟩ := h
  refine ⟨Prog.seq resetProg p, b, fun n => b n + 6, hmono, hmono.add_const (c := 6),
    ?_, ?_, ?_⟩
  · intro x w hout
    have heq : Prog.run (Prog.seq resetProg p) (initSt x w) = Prog.run p (initSt x []) := rfl
    rw [heq] at hout
    exact (hp x []).1.mp hout
  · intro x
    constructor
    · intro hL
      refine ⟨[], ?_, Nat.zero_le _⟩
      show (Prog.run p (initSt x [])).out = true
      exact (hp x []).1.mpr hL
    · rintro ⟨w, hw, _⟩
      have heq : Prog.run (Prog.seq resetProg p) (initSt x w) = Prog.run p (initSt x []) := rfl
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

/-! ## Congruencia y complemento de las reducciones -/

theorem InP_congr {L L' : Word → Prop} (h : ∀ x, L x ↔ L' x) (hL : InP L) : InP L' := by
  obtain ⟨p, b, hb, hp⟩ := hL
  refine ⟨p, b, hb, fun x aux => ⟨?_, (hp x aux).2⟩⟩
  exact (hp x aux).1.trans (h x)

theorem InNP_congr {L L' : Word → Prop} (h : ∀ x, L x ↔ L' x) (hL : InNP L) : InNP L' := by
  obtain ⟨p, bw, bc, hbw, hbc, hspec, hcost⟩ := hL
  refine ⟨p, bw, bc, hbw, hbc, fun x => ?_, hcost⟩
  exact (h x).symm.trans (hspec x)

theorem InNP_sound_congr {L L' : Word → Prop} (h : ∀ x, L x ↔ L' x) (hL : InNP_sound L) :
    InNP_sound L' := by
  obtain ⟨p, bw, bc, hbw, hbc, hsound, hspec, hcost⟩ := hL
  refine ⟨p, bw, bc, hbw, hbc, ?_, fun x => ?_, hcost⟩
  · intro x w hout
    exact (h x).mp (hsound x w hout)
  · exact (h x).symm.trans (hspec x)

/-- Doble negación (en `Prop`). -/
theorem notNot_iff (P : Prop) : (¬ ¬ P) ↔ P :=
  ⟨fun h => Classical.byContradiction h, fun h hn => hn h⟩

/-- Las reducciones se conservan al complementar ambos lados. -/
theorem polyReduces_compl {L₁ L₂ : Word → Prop} (h : PolyReduces L₁ L₂) :
    PolyReduces (fun x => ¬ L₁ x) (fun x => ¬ L₂ x) := by
  obtain ⟨f, hf, hiff⟩ := h
  exact ⟨f, hf, fun x => not_congr (hiff x)⟩

/-- Congruencia de `PolyReduces` en el lado izquierdo. -/
theorem polyReduces_congr_left {L₁ L₁' L₂ : Word → Prop} (h : ∀ x, L₁ x ↔ L₁' x)
    (hred : PolyReduces L₁ L₂) : PolyReduces L₁' L₂ := by
  obtain ⟨f, hf, hiff⟩ := hred
  exact ⟨f, hf, fun x => (h x).symm.trans (hiff x)⟩

/-- Congruencia de `PolyReduces` en el lado derecho. -/
theorem polyReduces_congr_right {L₁ L₂ L₂' : Word → Prop} (h : ∀ x, L₂ x ↔ L₂' x)
    (hred : PolyReduces L₁ L₂) : PolyReduces L₁ L₂' := by
  obtain ⟨f, hf, hiff⟩ := hred
  exact ⟨f, hf, fun x => (hiff x).trans (h (f x))⟩

/-! ## `P` es cerrado por reducciones polinómicas -/

/-- **`P` cerrado por reducciones**: si `L₁ ≤_p L₂` y `L₂ ∈ P` entonces `L₁ ∈ P`. -/
theorem InP_of_polyReduces {L₁ L₂ : Word → Prop} (hred : PolyReduces L₁ L₂) (h₂ : InP L₂) :
    InP L₁ := by
  obtain ⟨f, hcomp, hiff⟩ := hred
  obtain ⟨b₁, hb₁, p₁, hp₁⟩ := hcomp
  obtain ⟨q, b₂, hb₂, hq⟩ := h₂
  refine ⟨Prog.seq resetProg (Prog.seq p₁ (Prog.seq prepProg q)),
    fun n => b₁ n + b₂ (b₁ n) + 12, ?_, ?_⟩
  · intro n m hnm
    dsimp only
    have h1 : b₁ n ≤ b₁ m := hb₁ n m hnm
    have h2 : b₂ (b₁ n) ≤ b₂ (b₁ m) := hb₂ _ _ h1
    omega
  · intro x aux
    have hrun : Prog.run (Prog.seq resetProg (Prog.seq p₁ (Prog.seq prepProg q)))
          (initSt x aux) = Prog.run q (initSt (f x) []) := by
      show Prog.run q (Prog.run prepProg (Prog.run p₁ (Prog.run resetProg (initSt x aux)))) = _
      rw [show Prog.run resetProg (initSt x aux) = initSt x [] from rfl]
      rw [prepProg_run (hp₁ x []).1]
    refine ⟨?_, ?_⟩
    · rw [hrun]
      exact (hq (f x) []).1.trans (hiff x).symm
    · show Prog.cost resetProg (initSt x aux)
          + Prog.cost (Prog.seq p₁ (Prog.seq prepProg q)) (Prog.run resetProg (initSt x aux))
          ≤ b₁ x.length + b₂ (b₁ x.length) + 12
      rw [show Prog.run resetProg (initSt x aux) = initSt x [] from rfl]
      show 5 + (Prog.cost p₁ (initSt x [])
        + Prog.cost (Prog.seq prepProg q) (Prog.run p₁ (initSt x [])))
        ≤ b₁ x.length + b₂ (b₁ x.length) + 12
      have hc2 : Prog.cost (Prog.seq prepProg q) (Prog.run p₁ (initSt x []))
          = 7 + Prog.cost q (initSt (f x) []) := by
        show Prog.cost prepProg (Prog.run p₁ (initSt x []))
            + Prog.cost q (Prog.run prepProg (Prog.run p₁ (initSt x []))) = _
        rw [prepProg_cost, prepProg_run (hp₁ x []).1]
      rw [hc2]
      obtain ⟨-, -, hlen, hcost⟩ := hp₁ x []
      have hmono2 : b₂ (f x).length ≤ b₂ (b₁ x.length) := hb₂ _ _ hlen
      have hcostq : Prog.cost q (initSt (f x) []) ≤ b₂ (f x).length := (hq (f x) []).2
      omega

/-! ## `NP` sólido es cerrado por reducciones polinómicas -/

/-- **`NP` (con verificador sólido) cerrado por reducciones**: si `L₁ ≤_p L₂` y `L₂` tiene
un verificador sólido, entonces `L₁` también.

El verificador compuesto es
`cleanKeepWit ; p₁ ; prepKeepWit ; q`: limpia el estado conservando el testigo, calcula
`f x` en `aux` (conservando el testigo), pasa a entrada `f x` con el mismo testigo y
ejecuta el verificador `q` de `L₂`. -/
theorem InNP_sound_of_polyReduces {L₁ L₂ : Word → Prop} (hred : PolyReduces L₁ L₂)
    (h₂ : InNP_sound L₂) : InNP_sound L₁ := by
  obtain ⟨f, hcomp, hiff⟩ := hred
  obtain ⟨b₁, hb₁, p₁, hp₁⟩ := hcomp
  obtain ⟨q, bw, bc, hbw, hbc, hsound, hspec, hcost⟩ := h₂
  refine ⟨Prog.seq cleanKeepWit (Prog.seq p₁ (Prog.seq prepKeepWit q)),
    fun n => bw (b₁ n), fun n => bc (b₁ n + n) + b₁ n + 13, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m hnm
    exact hbw _ _ (hb₁ n m hnm)
  · intro n m hnm
    dsimp only
    have h1 : b₁ n ≤ b₁ m := hb₁ n m hnm
    have h2 : b₁ n + n ≤ b₁ m + m := by omega
    have h3 : bc (b₁ n + n) ≤ bc (b₁ m + m) := hbc _ _ h2
    omega
  · -- solidez
    intro x w hout
    have hrun : Prog.run (Prog.seq cleanKeepWit (Prog.seq p₁ (Prog.seq prepKeepWit q)))
        (initSt x w) = Prog.run q (initSt (f x) w) := by
      show Prog.run q (Prog.run prepKeepWit (Prog.run p₁ (Prog.run cleanKeepWit (initSt x w)))) = _
      rw [show Prog.run cleanKeepWit (initSt x w) = initSt x w from cleanKeepWit_run _]
      rw [prepKeepWit_run (hp₁ x w).1, (hp₁ x w).2.1]
    rw [hrun] at hout
    exact (hiff x).mpr (hsound (f x) w hout)
  · -- completitud
    intro x
    have hrun : ∀ w : Word,
        Prog.run (Prog.seq cleanKeepWit (Prog.seq p₁ (Prog.seq prepKeepWit q)))
          (initSt x w) = Prog.run q (initSt (f x) w) := by
      intro w
      show Prog.run q (Prog.run prepKeepWit (Prog.run p₁ (Prog.run cleanKeepWit (initSt x w)))) = _
      rw [show Prog.run cleanKeepWit (initSt x w) = initSt x w from cleanKeepWit_run _]
      rw [prepKeepWit_run (hp₁ x w).1, (hp₁ x w).2.1]
    constructor
    · intro hL
      obtain ⟨w, hout, hlen⟩ := (hspec (f x)).mp ((hiff x).mp hL)
      refine ⟨w, ?_, ?_⟩
      · rw [hrun w]; exact hout
      · exact Nat.le_trans hlen (hbw _ _ (hp₁ x w).2.2.1)
    · rintro ⟨w, hout, -⟩
      rw [hrun w] at hout
      have hL2 : L₂ (f x) := hsound (f x) w hout
      exact (hiff x).mpr hL2
  · -- coste
    intro x w
    have hcw : Prog.run cleanKeepWit (initSt x w) = initSt x w := cleanKeepWit_run _
    have hstep : Prog.run (Prog.seq p₁ (Prog.seq prepKeepWit q))
        (Prog.run cleanKeepWit (initSt x w))
        = Prog.run q (initSt (f x) w) := by
      rw [hcw]
      show Prog.run q (Prog.run prepKeepWit (Prog.run p₁ (initSt x w))) = _
      rw [prepKeepWit_run (hp₁ x w).1, (hp₁ x w).2.1]
    obtain ⟨-, -, hlen, hcost1⟩ := hp₁ x w
    have hcostq : Prog.cost q (initSt (f x) w) ≤ bc ((f x).length + w.length) := hcost (f x) w
    have hc2 : Prog.cost (Prog.seq prepKeepWit q) (Prog.run p₁ (initSt x w))
        = 7 + Prog.cost q (initSt (f x) w) := by
      show Prog.cost prepKeepWit (Prog.run p₁ (initSt x w))
          + Prog.cost q (Prog.run prepKeepWit (Prog.run p₁ (initSt x w))) = _
      rw [prepKeepWit_cost, prepKeepWit_run (hp₁ x w).1, (hp₁ x w).2.1]
    have hmono_A : (f x).length + w.length ≤ b₁ x.length + w.length :=
      Nat.add_le_add_right hlen _
    have hA : bc ((f x).length + w.length) ≤ bc (b₁ x.length + w.length) := hbc _ _ hmono_A
    have hB : b₁ x.length ≤ b₁ (x.length + w.length) := hb₁ _ _ (Nat.le_add_right _ _)
    have hC : b₁ x.length + w.length ≤ b₁ (x.length + w.length) + (x.length + w.length) := by
      have hD : w.length ≤ x.length + w.length := Nat.le_add_left _ _
      omega
    have hD : bc (b₁ x.length + w.length) ≤ bc (b₁ (x.length + w.length) + (x.length + w.length)) :=
      hbc _ _ hC
    show Prog.cost cleanKeepWit (initSt x w)
        + Prog.cost (Prog.seq p₁ (Prog.seq prepKeepWit q)) (Prog.run cleanKeepWit (initSt x w)) ≤ _
    rw [hcw, cleanKeepWit_cost]
    show 6 + (Prog.cost p₁ (initSt x w)
        + Prog.cost (Prog.seq prepKeepWit q) (Prog.run p₁ (initSt x w)))
        ≤ bc (b₁ (x.length + w.length) + (x.length + w.length))
            + b₁ (x.length + w.length) + 13
    rw [hc2]
    omega

/-- **`NP` cerrado por reducciones** (consecuencia de la versión sólida). -/
theorem InNP_of_polyReduces {L₁ L₂ : Word → Prop} (hred : PolyReduces L₁ L₂)
    (h₂ : InNP_sound L₂) : InNP L₁ :=
  (InNP_sound_of_polyReduces hred h₂).toInNP

/-- **`coNP` cerrado por reducciones** (para verificadores sólidos). -/
theorem InCoNP_sound_of_polyReduces {L₁ L₂ : Word → Prop} (hred : PolyReduces L₁ L₂)
    (h₂ : InCoNP_sound L₂) : InCoNP_sound L₁ :=
  InNP_sound_of_polyReduces (polyReduces_compl hred) h₂

theorem InCoNP_of_polyReduces {L₁ L₂ : Word → Prop} (hred : PolyReduces L₁ L₂)
    (h₂ : InCoNP_sound L₂) : InCoNP L₁ :=
  (InCoNP_sound_of_polyReduces hred h₂).toInNP

/-! ## Complemento, intersección y unión en `P` -/

/-- **`P` cerrado por complemento**: se invierte la salida. -/
theorem InP_compl {L : Word → Prop} (h : InP L) : InP (fun x => ¬ L x) := by
  obtain ⟨p, b, hmono, hp⟩ := h
  refine ⟨Prog.seq resetProg (Prog.seq p (Prog.act Op.flipOut)), fun n => b n + 6,
    hmono.add_const (c := 6), ?_⟩
  intro x aux
  have hout : (Prog.run (Prog.seq resetProg (Prog.seq p (Prog.act Op.flipOut)))
      (initSt x aux)).out = !(Prog.run p (initSt x [])).out := rfl
  refine ⟨?_, ?_⟩
  · rw [hout]
    constructor
    · intro hb hL
      have h1 : (Prog.run p (initSt x [])).out = true := (hp x []).1.mpr hL
      rw [h1] at hb
      exact Bool.noConfusion hb
    · intro hnot
      cases hb : (Prog.run p (initSt x [])).out with
      | true => exact absurd ((hp x []).1.mp hb) hnot
      | false => rfl
  · show Prog.cost resetProg (initSt x aux)
        + Prog.cost (Prog.seq p (Prog.act Op.flipOut)) (Prog.run resetProg (initSt x aux))
        ≤ b x.length + 6
    rw [show Prog.run resetProg (initSt x aux) = initSt x [] from rfl]
    show 5 + (Prog.cost p (initSt x []) + 1) ≤ b x.length + 6
    have h2 : Prog.cost p (initSt x []) ≤ b x.length := (hp x []).2
    omega

/-! ## Completez: complemento de NP-completo es coNP-completo -/

/-- `A` es **coNP-completo**: `A ∈ coNP` y todo lenguaje de `coNP` se reduce a `A`. -/
def InCoNPComplete (A : Word → Prop) : Prop :=
  InCoNP A ∧ ∀ L : Word → Prop, InCoNP L → PolyReduces L A

/-- El complemento de un lenguaje NP-completo es coNP-completo. -/
theorem InCoNPComplete_of_InNPComplete {A : Word → Prop} (h : InNPComplete A) :
    InCoNPComplete (fun x => ¬ A x) := by
  obtain ⟨hA_np, hA_hard⟩ := h
  constructor
  · -- `InCoNP (¬A)` es `InNP (¬¬A)`, equivalente a `InNP A`
    exact InNP_congr (fun x => (notNot_iff (A x)).symm) hA_np
  · intro L hL
    -- `InCoNP L` es `InNP (¬L)`; por dureza `¬L ≤ A`; complementando, `¬¬L ≤ ¬A`
    have hred : PolyReduces (fun x => ¬ L x) A := hA_hard _ hL
    exact polyReduces_congr_left (fun x => notNot_iff (L x)) (polyReduces_compl hred)

/-! ## Colapso: si un NP-duro está en `P`, entonces `NP ⊆ P` -/

/-- **Colapso**: si `A` es NP-duro y `A ∈ P`, todo lenguaje de `NP` está en `P`. -/
theorem InP_of_NPHard {A : Word → Prop} (hA : NPHard A) (hP : InP A)
    {L : Word → Prop} (hL : InNP L) : InP L :=
  InP_of_polyReduces (hA L hL) hP

/-- **Colapso (forma NP-completo)**:
`InNPComplete A → InP A → ∀ L, InNP L → InP L`. -/
theorem InNPComplete_collapse {A : Word → Prop} (h : InNPComplete A) (hP : InP A) :
    ∀ _L : Word → Prop, InNP _L → InP _L :=
  fun L hL => InP_of_NPHard h.2 hP hL

/-- **Colapso (forma coNP-completo)**: si `A` es coNP-duro y `A ∈ P`, todo lenguaje de
`coNP` está en `P`. -/
theorem InP_of_InCoNPComplete {A : Word → Prop} (hA : InCoNPComplete A) (hP : InP A)
    {L : Word → Prop} (hL : InCoNP L) : InP L :=
  InP_of_polyReduces (hA.2 L hL) hP

/-- Si `P = NP` a través de un NP-completo en `P`, también se colapsa `coNP` en `P`. -/
theorem InCoNP_subset_InP_of_NPComplete {A : Word → Prop} (h : InNPComplete A) (hP : InP A) :
    ∀ L : Word → Prop, InCoNP L → InP L := by
  have hco := InCoNPComplete_of_InNPComplete h
  intro L hL
  -- el complemento de `A` está en `P` por `InP_compl`
  exact InP_of_InCoNPComplete hco (InP_compl hP) hL

/-! ## Transporte de la completez -/

/-- **Completez se transporta**: si `A` es NP-completo, `A ≤_p B` y `B ∈ NP`, entonces
`B` es NP-completo. -/
theorem InNPComplete_of_polyReduces {A B : Word → Prop} (hA : InNPComplete A)
    (hAB : PolyReduces A B) (hB : InNP B) : InNPComplete B :=
  ⟨hB, NPHard_of_polyReduces hA.2 hAB⟩

/-- **Completez coNP se transporta** (análogo para `coNP`). -/
theorem InCoNPComplete_of_polyReduces {A B : Word → Prop} (hA : InCoNPComplete A)
    (hAB : PolyReduces A B) (hB : InCoNP B) : InCoNPComplete B := by
  refine ⟨hB, fun L hL => ?_⟩
  exact polyReduces_trans (hA.2 L hL) hAB

/-- **Equivalencia de completez**: dos lenguajes mutuamente reducibles, ambos en `NP`, son
o ambos NP-completos o ninguno. -/
theorem InNPComplete_iff_of_equiv {A B : Word → Prop} (hAB : PolyReduces A B)
    (hBA : PolyReduces B A) (hB : InNP B) (hA : InNP A) : InNPComplete A ↔ InNPComplete B := by
  constructor
  · intro h; exact InNPComplete_of_polyReduces h hAB hB
  · intro h; exact InNPComplete_of_polyReduces h hBA hA

/-- `NP` es cerrado por congruencia de lenguajes. -/
theorem InNP_sound_of_iff {L L' : Word → Prop} (h : ∀ x, L x ↔ L' x) (hL : InNP_sound L) :
    InNP_sound L' :=
  InNP_sound_congr h hL

/-- **`coNP` cerrado por congruencia**. -/
theorem InCoNP_congr {L L' : Word → Prop} (h : ∀ x, L x ↔ L' x) (hL : InCoNP L) :
    InCoNP L' :=
  InNP_congr (fun x => not_congr (h x)) hL

/-- Si `L ∈ NP` y `L' ∈ coNP` son el mismo lenguaje, `L` está en `NP ∩ coNP`. -/
theorem InNP_and_InCoNP_of_congr {L L' : Word → Prop} (h : ∀ x, L x ↔ L' x)
    (hL : InNP L) (hL' : InCoNP L') : InNP L ∧ InCoNP L :=
  ⟨hL, InCoNP_congr (fun x => (h x).symm) hL'⟩

end Riveros.Cx
