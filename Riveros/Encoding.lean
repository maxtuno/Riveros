import Riveros.Contain
import Riveros.Complexity

/-!
# P14.3 — Codificación de instancias CNF en `Word`

Para hablar de lenguajes sobre `Word` (`List Bool`) hace falta una codificación
**inyectiva** de las instancias:

- 2 bits por variable: `ff` = ausente, `tf` = literal positivo, `ft` = literal negativo
  (el código `tt` no se produce; al decodificar se lee como ausente).
- `encClause n C : Word` — `2n` bits, variables en orden creciente.
- `encCNF n F : Word` — concatenación de las cláusulas codificadas.
- `decClauseR n` — decodifica una cláusula y devuelve el resto de la palabra.
- `decClausesSucc m fuel` — decodifica una lista de cláusulas (recursión con «fuel»).

Resultado: **`decClauseR_enc`** (cada cláusula codificada consume exactamente `2n` bits) y
**`decCNF_enc_succ`**: `decClausesSucc m (|F|+1) (encCNF (m+1) F) = some F`, es decir la codificación se recupera por decodificación y es inyectiva (`encCNF_inj_succ`),
recupera por decodificación.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

open Riveros.SAT

/-! ## Símbolos (2 bits por variable) -/

/-- Segundo bit de un literal: `pos ↦ false`, `neg ↦ true`. -/
def bitOfSign : Sign → Bool
  | .pos => false
  | .neg => true

/-- Decodifica 2 bits en un literal (el código `tt` se lee como ausente). -/
def decSym (b1 b2 : Bool) : Option Sign :=
  if b1 then some (if b2 then Sign.neg else Sign.pos) else none

theorem decSym_encSym_neg : decSym true true = some Sign.neg := rfl
theorem decSym_encSym_pos : decSym true false = some Sign.pos := rfl
theorem decSym_encSym_none : decSym false false = none := rfl

/-! ## Cláusulas -/

/-- Codificación de una cláusula: `2n` bits, variables en orden creciente. -/
def encClause : (n : Nat) → Clause n → Word
  | 0, _ => []
  | n + 1, C =>
      match C 0 with
      | none => false :: false :: encClause n (fun i => C i.succ)
      | some s => true :: bitOfSign s :: encClause n (fun i => C i.succ)

/-- Decodifica una cláusula de `2n` bits y devuelve el resto de la palabra. -/
def decClauseR : (n : Nat) → Word → Option (Clause n × Word)
  | 0, w => some ((fun i : Fin 0 => i.elim0), w)
  | n + 1, [] => none
  | n + 1, [_] => none
  | n + 1, b1 :: b2 :: rest =>
      match decClauseR n rest with
      | none => none
      | some (C, r) =>
          some ((fun i : Fin (n + 1) =>
            Fin.cases (motive := fun _ => Option Sign) (decSym b1 b2) (fun j => C j) i), r)

/-- **La decodificación invierte la codificación** (con resto arbitrario): cada cláusula
codificada consume exactamente sus `2n` bits y deja intacto el resto. -/
theorem decClauseR_enc : (n : Nat) → (C : Clause n) → (rest : Word) →
    decClauseR n (encClause n C ++ rest) = some (C, rest)
  | 0, C, rest => by
      have hC : C = (fun i : Fin 0 => i.elim0) := by funext i; exact i.elim0
      show (some ((fun i : Fin 0 => i.elim0), rest)) = some (C, rest)
      rw [hC]
  | n + 1, C, rest => by
      cases hC0 : C 0 with
      | none =>
          -- la cabeza es `none`: dos bits `ff`
          have hw : encClause (n + 1) C ++ rest
              = false :: false :: (encClause n (fun i => C i.succ) ++ rest) := by
            show (match C 0 with
              | none => false :: false :: encClause n (fun i => C i.succ)
              | some s => true :: bitOfSign s :: encClause n (fun i => C i.succ)) ++ rest = _
            rw [hC0]
            rfl
          rw [hw]
          show (match decClauseR n (encClause n (fun i => C i.succ) ++ rest) with
            | none => none
            | some (C', r) =>
                some ((fun i : Fin (n + 1) =>
                  Fin.cases (motive := fun _ => Option Sign) (decSym false false)
                    (fun j => C' j) i), r)) = _
          rw [decClauseR_enc n (fun i => C i.succ) rest]
          show some ((fun i : Fin (n + 1) =>
            Fin.cases (motive := fun _ => Option Sign) (decSym false false)
              (fun j => (fun i => C i.succ) j) i), rest) = some (C, rest)
          simp only [Option.some.injEq, Prod.mk.injEq]
          refine ⟨?_, trivial⟩
          funext i
          cases i using Fin.cases with
          | zero => rw [hC0]; rfl
          | succ j => rfl
      | some s =>
          have hw : encClause (n + 1) C ++ rest
              = true :: bitOfSign s :: (encClause n (fun i => C i.succ) ++ rest) := by
            show (match C 0 with
              | none => false :: false :: encClause n (fun i => C i.succ)
              | some s => true :: bitOfSign s :: encClause n (fun i => C i.succ)) ++ rest = _
            rw [hC0]
            rfl
          rw [hw]
          show (match decClauseR n (encClause n (fun i => C i.succ) ++ rest) with
            | none => none
            | some (C', r) =>
                some ((fun i : Fin (n + 1) =>
                  Fin.cases (motive := fun _ => Option Sign) (decSym true (bitOfSign s))
                    (fun j => C' j) i), r)) = _
          rw [decClauseR_enc n (fun i => C i.succ) rest]
          show some ((fun i : Fin (n + 1) =>
            Fin.cases (motive := fun _ => Option Sign) (decSym true (bitOfSign s))
              (fun j => (fun i => C i.succ) j) i), rest) = some (C, rest)
          simp only [Option.some.injEq, Prod.mk.injEq]
          refine ⟨?_, trivial⟩
          funext i
          cases i using Fin.cases with
          | zero =>
              rw [hC0]
              cases s <;> rfl
          | succ j => rfl

/-- **Cada cláusula ocupa exactamente `2n` bits.** -/
theorem encClause_length : (n : Nat) → (C : Clause n) →
    (encClause n C).length = 2 * n
  | 0, _ => rfl
  | n + 1, C => by
      show List.length (match C 0 with
        | none => false :: false :: encClause n (fun i => C i.succ)
        | some s => true :: bitOfSign s :: encClause n (fun i => C i.succ)) = 2 * (n + 1)
      cases hC : C 0 with
      | none =>
          simp only [List.length_cons, encClause_length n (fun i => C i.succ)]
          omega
      | some s =>
          simp only [List.length_cons, encClause_length n (fun i => C i.succ)]
          omega

/-! ## Listas de cláusulas -/

/-- Codificación de una CNF: concatenación de las cláusulas codificadas. -/
def encCNF (n : Nat) (F : CNF n) : Word := F.flatMap (encClause n)

theorem encCNF_cons (n : Nat) (C : Clause n) (T : CNF n) :
    encCNF n (C :: T) = encClause n C ++ encCNF n T := rfl

theorem encCNF_nil (n : Nat) : encCNF n [] = [] := rfl

/-- Decodificación de una lista de cláusulas con «fuel» (cada paso consume `2n ≥ 2`
bits, así que el fuel basta si es mayor que el número de cláusulas). -/
def decClausesSucc (m : Nat) : Nat → Word → Option (CNF (m + 1))
  | 0, _ => none
  | fuel + 1, w =>
      match w with
      | [] => some []
      | _ :: _ =>
          match decClauseR (m + 1) w with
          | none => none
          | some (C, r) =>
              match decClausesSucc m fuel r with
              | none => none
              | some T => some (C :: T)

/-- **La decodificación invierte la codificación** para listas de cláusulas. -/
theorem decClausesSucc_enc : (m : Nat) → (F : CNF (m + 1)) → (fuel : Nat) →
    F.length < fuel → decClausesSucc m fuel (encCNF (m + 1) F) = some F := by
  intro m F
  induction F with
  | nil =>
      intro fuel hfuel
      cases fuel with
      | zero => exact absurd hfuel (Nat.not_lt_zero _)
      | succ fuel => rfl
  | cons C T ih =>
      intro fuel hfuel
      cases fuel with
      | zero => exact absurd hfuel (Nat.not_lt_zero _)
      | succ fuel =>
          have hne : encCNF (m + 1) (C :: T) ≠ [] := by
            intro h
            have hlen : (encCNF (m + 1) (C :: T)).length
                = 2 * (m + 1) + (encCNF (m + 1) T).length := by
              show (encClause (m + 1) C ++ encCNF (m + 1) T).length = _
              rw [List.length_append, encClause_length]
            rw [h, List.length_nil] at hlen
            omega
          show (match encCNF (m + 1) (C :: T) with
            | [] => some []
            | _ :: _ =>
                match decClauseR (m + 1) (encCNF (m + 1) (C :: T)) with
                | none => none
                | some (C', r) =>
                    match decClausesSucc m fuel r with
                    | none => none
                    | some T' => some (C' :: T')) = some (C :: T)
          split
          · rename_i heq
            exact absurd heq hne
          · rename_i b rest
            have hstep : decClauseR (m + 1) (encCNF (m + 1) (C :: T))
                = some (C, encCNF (m + 1) T) :=
              decClauseR_enc (m + 1) C (encCNF (m + 1) T)
            rw [hstep]
            simp only []
            have hfuel' : T.length < fuel := by
              simp only [List.length_cons] at hfuel
              omega
            rw [ih fuel hfuel']

/-- **La codificación de CNF se recupera por decodificación** (fuel `|F| + 1`), para
`n = m + 1` variables. -/
theorem decCNF_enc_succ (m : Nat) (F : CNF (m + 1)) :
    decClausesSucc m (F.length + 1) (encCNF (m + 1) F) = some F :=
  decClausesSucc_enc m F (F.length + 1) (Nat.lt_succ_self _)

/-- **La codificación de CNF es inyectiva** (consecuencia de que se recupera por
decodificación), para `n = m + 1` variables. -/
theorem encCNF_inj_succ (m : Nat) {F G : CNF (m + 1)}
    (h : encCNF (m + 1) F = encCNF (m + 1) G) : F = G := by
  have h1 := decClausesSucc_enc m F (F.length + G.length + 1) (by omega)
  have h2 := decClausesSucc_enc m G (F.length + G.length + 1) (by omega)
  rw [← h] at h2
  rw [h1] at h2
  exact Option.some.inj h2

/-! ## Cabecera con la aridad e instancias -/

/-- `getD` de una lista concatenada (caso `i < |xs|`). -/
theorem getD_append_lt : (xs ys : Word) → (i : Nat) → i < xs.length →
    (xs ++ ys).getD i false = xs.getD i false := by
  intro xs ys i hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_ge : (xs ys : Word) → (i : Nat) → xs.length ≤ i →
    (xs ++ ys).getD i false = ys.getD (i - xs.length) false := by
  intro xs ys i hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem replicate_getD_true : (n : Nat) → (i : Nat) → i < n →
    (List.replicate n true).getD i false = true := by
  intro n i hi
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_replicate]
  simp [hi]

/-- Cabecera unaria: `n` unos seguidos de un cero. -/
def header (n : Nat) : Word := List.replicate n true ++ [false]

theorem header_length (n : Nat) : (header n).length = n + 1 := by
  rw [header, List.length_append, List.length_replicate]
  simp

theorem header_getD_lt {n i : Nat} (hi : i < n) : (header n).getD i false = true := by
  rw [header, getD_append_lt _ _ i (by rw [List.length_replicate]; exact hi)]
  exact replicate_getD_true n i hi

theorem header_getD_eq (n : Nat) : (header n).getD n false = false := by
  rw [header, getD_append_ge _ _ n (by rw [List.length_replicate]; exact Nat.le_refl n)]
  have h : n - (List.replicate n true).length = 0 := by
    rw [List.length_replicate]
    omega
  rw [h]
  rfl

/-- Instancia: cabecera con la aridad `m + 1` y la CNF codificada. -/
def encInst (m : Nat) (F : CNF (m + 1)) : Word := header (m + 1) ++ encCNF (m + 1) F

theorem encInst_length (m : Nat) (F : CNF (m + 1)) :
    (encInst m F).length = (m + 2) + (encCNF (m + 1) F).length := by
  rw [encInst, List.length_append, header_length]

theorem encInst_getD_header (m : Nat) (F : CNF (m + 1)) {i : Nat} (hi : i < m + 1) :
    (encInst m F).getD i false = true := by
  rw [encInst, getD_append_lt _ _ i (by rw [header_length]; omega)]
  exact header_getD_lt hi

theorem encInst_getD_terminator (m : Nat) (F : CNF (m + 1)) :
    (encInst m F).getD (m + 1) false = false := by
  rw [encInst, getD_append_lt _ _ (m + 1) (by rw [header_length]; omega)]
  exact header_getD_eq (m + 1)

theorem encInst_getD_body (m : Nat) (F : CNF (m + 1)) {i : Nat} (hi : m + 2 ≤ i) :
    (encInst m F).getD i false = (encCNF (m + 1) F).getD (i - (m + 2)) false := by
  have hidx : i - (header (m + 1)).length = i - (m + 2) := by
    rw [header_length]
  rw [encInst, getD_append_ge _ _ i (by rw [header_length]; omega), hidx]

/-- `satLang w` : la palabra es la codificación de una CNF satisfacible. -/
def satLang (w : Word) : Prop :=
  ∃ (m : Nat) (F : CNF (m + 1)), w = encInst m F
    ∧ ∃ a : Assignment (m + 1), falsifies F a = false

/-- `unsatLang` : la palabra codifica una CNF insatisfacible. -/
def unsatLang (w : Word) : Prop := ¬ satLang w

theorem unsatLang_eq (w : Word) : unsatLang w ↔ ¬ satLang w := Iff.rfl

/-- Si una CNF codificada tiene un modelo, su instancia está en `satLang`. -/
theorem satLang_of_sat (m : Nat) (F : CNF (m + 1))
    (h : ∃ a : Assignment (m + 1), falsifies F a = false) :
    satLang (encInst m F) :=
  ⟨m, F, rfl, h⟩

end Riveros.Cx
