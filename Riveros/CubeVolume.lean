import Riveros.Cubes

/-!
# P1.9 (volumen) — `|Q(p)| = 2^{# libres}`

Fuente: O. Riveros, *COVERTRACE-SAT: subcubos disjuntos* §2.1
(Def. 2.1: `vol(p) = |Q(p)| = 2^{n−k(p)}`, donde `k(p) = |supp(p)|` es el ancho);
*A Generalization of the SAT Equation Theorem…* §2 (subcubo `Q(p(C))`).

Aquí se cierra el punto pendiente de P1.9: el cardinal de un subcubo es una potencia
de 2 con exponente el número de coordenadas libres. En particular, para una cláusula,
`|Q(p(C))| = 2^{|M_C|}` (las variables ausentes son las libres).

Contenido:

- `freeCount`: número de coordenadas libres de un patrón.
- `patHeadOK` e `inCube_consAssign_iff`: descomposición del subcubo por la primera
  coordenada.
- `satCount_succ`, `satCount_and_const`: lemas de conteo.
- **`satCount_inCube`**: `satCount n (inCube p) = 2^{freeCount n p}`.
- **`satCount_clauseFalse`**: `|Q(p(C))| = 2^{|M_C|}`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Coordenadas libres y cabeza del patrón -/

/-- Número de coordenadas libres de un patrón (`= n − k(p)`). -/
def freeCount : (n : Nat) → (Fin n → Option Bool) → Nat
  | 0, _ => 0
  | n + 1, p => (if p 0 = none then 1 else 0) + freeCount n (fun i => p i.succ)

/-- Cabeza del patrón: ¿acepta el valor `b` en la coordenada 0? -/
def patHeadOK {n : Nat} (p : Fin (n + 1) → Option Bool) (b : Bool) : Bool :=
  match p 0 with
  | none => true
  | some c => (b == c)

/-- Descomposición del subcubo por la primera coordenada. -/
theorem inCube_consAssign_iff {n : Nat} (p : Fin (n + 1) → Option Bool) (b : Bool)
    (a : Assignment n) :
    inCube p (consAssign b a) = true ↔
      patHeadOK p b = true ∧ inCube (fun i => p i.succ) a = true := by
  rw [inCube_eq_true, inCube_eq_true]
  constructor
  · intro h
    refine ⟨?_, fun i c hc => h i.succ c hc⟩
    cases hp0 : p 0 with
    | none => simp [patHeadOK, hp0]
    | some c =>
        have h0 := h 0 c hp0
        simp only [consAssign_zero] at h0
        simp [patHeadOK, hp0, h0]
  · rintro ⟨h0, ht⟩ i
    cases i using Fin.cases with
    | zero =>
        intro c hc
        cases hp0 : p 0 with
        | none => rw [hp0] at hc; cases hc
        | some c0 =>
            rw [hp0] at hc
            have hc' : c = c0 := (Option.some.inj hc).symm
            subst hc'
            simp [patHeadOK, hp0] at h0
            exact h0
    | succ j => intro c hc; exact ht j c hc

/-! ## Lemas de conteo -/

/-- La `#SAT` de un predicado sobre `n+1` variables se parte en los dos bloques de la
primera coordenada. -/
theorem satCount_succ (n : Nat) (q : Assignment (n + 1) → Bool) :
    satCount (n + 1) q
      = satCount n (fun a => q (consAssign false a))
        + satCount n (fun a => q (consAssign true a)) := by
  show ((allAssignments (n + 1)).filter q).length = _
  show ((List.filter q (((allAssignments n).map (consAssign false))
        ++ ((allAssignments n).map (consAssign true)))).length) = _
  rw [List.filter_append, List.filter_map, List.filter_map, List.length_append,
    List.length_map, List.length_map]
  rfl

/-- Conjuntar con una constante: si es `false` no se cuenta nada. -/
theorem satCount_and_const (n : Nat) (c : Bool) (q : Assignment n → Bool) :
    satCount n (fun a => c && q a) = if c then satCount n q else 0 := by
  cases c with
  | true =>
      have hfun : (fun a : Assignment n => true && q a) = q := by
        funext a; simp
      rw [hfun]
      simp
  | false =>
      simp [satCount]

/-- Conteo de un subcubo partido por la primera coordenada. -/
theorem satCount_inCube_succ (n : Nat) (p : Fin (n + 1) → Option Bool) :
    satCount (n + 1) (inCube p)
      = (if patHeadOK p false then satCount n (inCube (fun i => p i.succ)) else 0)
        + (if patHeadOK p true then satCount n (inCube (fun i => p i.succ)) else 0) := by
  rw [satCount_succ]
  have hb : ∀ b : Bool,
      (fun a : Assignment n => inCube p (consAssign b a))
        = fun a => patHeadOK p b && inCube (fun i => p i.succ) a := by
    intro b
    funext a
    exact bool_eq_of_iff (by rw [Bool.and_eq_true]; exact inCube_consAssign_iff p b a)
  rw [hb false, hb true, satCount_and_const, satCount_and_const]

/-! ## P1.9: el volumen del subcubo -/

/-- **Volumen de un subcubo** (Def. 2.1, `vol(p) = 2^{n−k(p)}`):
`satCount n (inCube p) = 2^{freeCount n p}`. -/
theorem satCount_inCube : (n : Nat) → (p : Fin n → Option Bool) →
    satCount n (inCube p) = 2 ^ freeCount n p
  | 0, p => by
      have hin : inCube p = (fun _ => true) := by
        funext a
        rfl
      rw [hin]
      rfl
  | n + 1, p => by
      rw [satCount_inCube_succ]
      rw [satCount_inCube n (fun i => p i.succ)]
      cases hp0 : p 0 with
      | none =>
          have hf : patHeadOK p false = true := by simp [patHeadOK, hp0]
          have ht : patHeadOK p true = true := by simp [patHeadOK, hp0]
          have hfc : freeCount (n + 1) p = 1 + freeCount n (fun i => p i.succ) := by
            simp [freeCount, hp0]
          rw [hf, ht, hfc]
          simp only [Nat.pow_add, Nat.pow_one]
          simp
          omega
      | some c =>
          cases c with
          | false =>
              have hf : patHeadOK p false = true := by simp [patHeadOK, hp0]
              have ht : patHeadOK p true = false := by simp [patHeadOK, hp0]
              have hfc : freeCount (n + 1) p = freeCount n (fun i => p i.succ) := by
                simp [freeCount, hp0]
              rw [hf, ht, hfc]
              simp
          | true =>
              have hf : patHeadOK p false = false := by simp [patHeadOK, hp0]
              have ht : patHeadOK p true = true := by simp [patHeadOK, hp0]
              have hfc : freeCount (n + 1) p = freeCount n (fun i => p i.succ) := by
                simp [freeCount, hp0]
              rw [hf, ht, hfc]
              simp

/-! ## P1.9: el volumen del subcubo de una cláusula, `2^{|M_C|}` -/

/-- El conjunto de asignaciones que falsifican una cláusula es el subcubo de su
patrón: `clauseFalse C = inCube (clausePattern C)`. -/
theorem clauseFalse_eq_inCube {n : Nat} (C : Clause n) :
    clauseFalse C = inCube (clausePattern C) := by
  funext a
  exact bool_eq_of_iff (by rw [clauseFalse_iff_cube, inCube_eq_true])

/-- Las coordenadas libres del patrón de una cláusula son exactamente las variables
ausentes `M_C`. -/
theorem freeCount_clausePattern : (n : Nat) → (C : Clause n) →
    freeCount n (clausePattern C) = (absentWeights n C).length
  | 0, C => rfl
  | n + 1, C => by
      have ih := freeCount_clausePattern n (fun i => C i.succ)
      have hhead : (clausePattern (n := n + 1) C 0 = none) ↔ (C 0 = none) := by
        cases hC : C 0 with
        | none => simp [clausePattern, hC]
        | some s => simp [clausePattern, hC]
      have hcomp : (fun i : Fin n => clausePattern (n := n + 1) C i.succ)
          = clausePattern (fun i => C i.succ) := rfl
      show (if clausePattern (n := n + 1) C 0 = none then 1 else 0)
          + freeCount n (fun i => clausePattern (n := n + 1) C i.succ)
        = (absentWeights (n + 1) C).length
      rw [hcomp, ih]
      cases hC : C 0 with
      | none =>
          have hpat : clausePattern (n := n + 1) C 0 = none := by simp [clausePattern, hC]
          rw [hpat]
          show (if (none : Option Bool) = none then 1 else 0)
              + (absentWeights n (fun i => C i.succ)).length
            = ((match C 0 with | none => [2 ^ n] | some _ => [])
                ++ absentWeights n (fun i => C i.succ)).length
          rw [hC]
          simp
          omega
      | some s =>
          have hpat : clausePattern (n := n + 1) C 0 ≠ none := by simp [clausePattern, hC]
          rw [ite_eq_right hpat]
          show 0 + (absentWeights n (fun i => C i.succ)).length
            = ((match C 0 with | none => [2 ^ n] | some _ => [])
                ++ absentWeights n (fun i => C i.succ)).length
          rw [hC]
          simp

/-- **P1.9, volumen del subcubo de una cláusula**: `|Q(p(C))| = 2^{|M_C|}`. -/
theorem satCount_clauseFalse {n : Nat} (C : Clause n) :
    satCount n (clauseFalse C) = 2 ^ (absentWeights n C).length := by
  rw [clauseFalse_eq_inCube, satCount_inCube, freeCount_clausePattern]

/-! ## Comprobaciones por evaluación -/

/-- `n = 3`, `C = (x1 ∨ ¬x2)` con `x3` ausente: `|Q(p(C))| = 2^1 = 2`
(la cláusula es falsa en `x1 = 0, x2 = 1`, con `x3` libre). -/
example : satCount 3 (clauseFalse (mk3 (some .pos) (some .neg) none)) = 2 := by decide

/-- `n = 3`, cláusula de ancho 3: el subcubo es un punto, `|Q| = 2^0 = 1`. -/
example : satCount 3 (clauseFalse (mk3 (some .pos) (some .pos) (some .neg))) = 1 := by decide

/-- `n = 3`, cláusula vacía (ningún literal): el subcubo es todo `{0,1}^3`, `|Q| = 2^3 = 8`. -/
example : satCount 3 (clauseFalse (mk3 none none none)) = 8 := by decide

/-- Consistencia con el conteo de la máscara: `popcnt (mask n (clauseFalse C)) = |Q(p(C))|`. -/
example : popcnt (mask 3 (clauseFalse (mk3 (some .pos) (some .neg) none))) = 2 := by decide

end Riveros.SAT
