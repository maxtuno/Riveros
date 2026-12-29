import Init

/-!
# La Ecuación SAT generalizada — formalización en Lean 4 (núcleo, sin Mathlib)

Fuente: O. Riveros,
  *A Generalization of the SAT Equation Theorem to Arbitrary CNF Formulas via
  Bitwise OR Encoding* (Teorema 5.1), y
  *Conexiones SAT–COVERTRACE* (Teorema 3.1, identidad fundamental).

Convención: el valor `true` de una variable representa 1 y `false` representa 0.
Un literal positivo `+i` es falso cuando `x i = false`; un literal negativo `-i`
es falso cuando `x i = true`. Una cláusula es falsa si todos sus literales
presentes son falsos; los literales ausentes no imponen condición.

La posición binaria de una asignación `a : Fin n → Bool` es
`pos a = Σ_{i=0}^{n-1} [a i] · 2^{n-1-i}`, definida recursivamente (bit más
significativo primero).

El entero de la Ecuación SAT de un predicado `p` sobre asignaciones es
`mask p = Σ_{a : p a} 2^{pos a}`. El teorema principal `mask_testBit` prueba que
`(mask p).testBit (pos a) = p a` para toda asignación `a`: el bit en la posición
de `a` es exactamente el valor de verdad de `p a`. No hay acarreos porque las
posiciones de asignaciones distintas son distintas (lema `pos_inj`).

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo), sin `sorry`, sin axiomas añadidos.
-/

namespace Riveros.SAT

/-- Asignación de verdad sobre `n` variables. `true` = 1, `false` = 0. -/
abbrev Assignment (n : Nat) := Fin n → Bool

/-! ## Posición binaria y enumeración de asignaciones -/

/-- Posición binaria de una asignación (bit más significativo primero):
`pos a = Σ_{i=0}^{n-1} [a i] · 2^{n-1-i}`. -/
def pos : {n : Nat} → Assignment n → Nat
  | 0, _ => 0
  | n + 1, a => (if a 0 then 2 ^ n else 0) + pos (fun (i : Fin n) => a i.succ)

/-- Toda posición es menor que `2 ^ n`. -/
theorem pos_lt : (n : Nat) → (a : Assignment n) → pos a < 2 ^ n
  | 0, a => by
      show (0 : Nat) < 2 ^ 0
      decide
  | n + 1, a => by
      show (if a 0 then 2 ^ n else 0) + pos (fun (i : Fin n) => a i.succ) < 2 ^ (n + 1)
      have h : pos (fun (i : Fin n) => a i.succ) < 2 ^ n := pos_lt n _
      have hp : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
      rw [Nat.pow_succ]
      cases a 0 <;> simp <;> omega

/-- Las posiciones de asignaciones distintas son distintas. -/
theorem pos_inj : (n : Nat) → (a b : Assignment n) → pos a = pos b → a = b
  | 0, _, _, _ => by funext i; exact i.elim0
  | n + 1, a, b, h => by
      have ha : pos (fun (i : Fin n) => a i.succ) < 2 ^ n := pos_lt n _
      have hb : pos (fun (i : Fin n) => b i.succ) < 2 ^ n := pos_lt n _
      have h' : (if a 0 then 2 ^ n else 0) + pos (fun (i : Fin n) => a i.succ)
              = (if b 0 then 2 ^ n else 0) + pos (fun (i : Fin n) => b i.succ) := h
      have h0 : a 0 = b 0 := by
        cases ha0 : a 0 <;> cases hb0 : b 0
        · rfl
        · simp [ha0, hb0] at h'; omega
        · simp [ha0, hb0] at h'; omega
        · rfl
      have ht : (fun (i : Fin n) => a i.succ) = (fun (i : Fin n) => b i.succ) := by
        apply pos_inj n
        cases ha0 : a 0 <;> cases hb0 : b 0
        · simp [ha0, hb0] at h'; omega
        · simp [ha0, hb0] at h'; omega
        · simp [ha0, hb0] at h'; omega
        · simp [ha0, hb0] at h'; omega
      funext i
      exact Fin.cases h0 (fun j => congrFun ht j) i

/-- Fija la primera variable al valor `b` y conserva la cola `a`. -/
def consAssign (b : Bool) {n : Nat} (a : Assignment n) : Assignment (n + 1) :=
  fun i => Fin.cases b a i

@[simp] theorem consAssign_zero (b : Bool) {n : Nat} (a : Assignment n) :
    consAssign b a 0 = b := rfl

@[simp] theorem consAssign_succ (b : Bool) {n : Nat} (a : Assignment n) (i : Fin n) :
    consAssign b a i.succ = a i := rfl

/-- Una asignación queda determinada por su primera coordenada y su cola. -/
theorem consAssign_eta {n : Nat} (a : Assignment (n + 1)) :
    consAssign (a 0) (fun i : Fin n => a i.succ) = a := by
  funext i
  exact Fin.cases rfl (fun j => rfl) i

/-- Enumeración de todas las asignaciones sobre `n` variables (orden binario:
primero las de primera coordenada `false`, luego las de `true`). -/
def allAssignments : (n : Nat) → List (Assignment n)
  | 0 => [fun i : Fin 0 => i.elim0]
  | n + 1 => ((allAssignments n).map (consAssign false))
             ++ ((allAssignments n).map (consAssign true))

/-- La enumeración es exhaustiva. -/
theorem mem_allAssignments : (n : Nat) → (a : Assignment n) → a ∈ allAssignments n
  | 0, a => by
      show a ∈ [fun i : Fin 0 => i.elim0]
      have h : a = (fun i : Fin 0 => i.elim0) := by funext i; exact i.elim0
      rw [h]
      exact List.mem_singleton.mpr rfl
  | n + 1, a => by
      have ih : (fun i : Fin n => a i.succ) ∈ allAssignments n := mem_allAssignments n _
      have hmem : consAssign (a 0) (fun i : Fin n => a i.succ) ∈ allAssignments (n + 1) := by
        show consAssign (a 0) (fun i : Fin n => a i.succ)
          ∈ ((allAssignments n).map (consAssign false))
            ++ ((allAssignments n).map (consAssign true))
        cases a 0
        · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))
      rwa [consAssign_eta] at hmem

/-- La enumeración no tiene repeticiones. -/
theorem nodup_allAssignments : (n : Nat) → (allAssignments n).Nodup
  | 0 => by simp [allAssignments]
  | n + 1 => by
      have ih := nodup_allAssignments n
      show (((allAssignments n).map (consAssign false))
            ++ ((allAssignments n).map (consAssign true))).Nodup
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact List.Pairwise.map (consAssign false) (fun _ _ hne heq => hne (by
          funext i
          exact congrFun heq i.succ)) ih
      · exact List.Pairwise.map (consAssign true) (fun _ _ hne heq => hne (by
          funext i
          exact congrFun heq i.succ)) ih
      · intro x hx y hy heq
        rw [List.mem_map] at hx
        rw [List.mem_map] at hy
        obtain ⟨x', _, rfl⟩ := hx
        obtain ⟨y', _, rfl⟩ := hy
        have h := congrFun heq 0
        simp at h

/-! ## Sumas de potencias de 2 sin acarreo -/

/-- Suma de las potencias `2^e` para `e` en una lista. -/
def powSum (l : List Nat) : Nat := (l.map (fun e => 2 ^ e)).sum

theorem powSum_cons (e : Nat) (t : List Nat) :
    powSum (e :: t) = 2 ^ e + powSum t := by
  simp [powSum]

/-- Si el bit `e` de `x` es 0 y `x < 2^{e+1}`, entonces `x < 2^e`. -/
theorem lt_two_pow_of_testBit_false (x e : Nat) (hx : x < 2 ^ (e + 1))
    (hb : x.testBit e = false) : x < 2 ^ e := by
  have hp : 0 < 2 ^ e := Nat.pow_pos (by decide : 0 < 2)
  have hdiv : x / 2 ^ e < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, ← Nat.pow_succ]
    exact hx
  have hbit : x.testBit e = decide (x / 2 ^ e % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [hb] at hbit
  have hne : x / 2 ^ e % 2 ≠ 1 := by
    intro h
    rw [h] at hbit
    exact Bool.noConfusion hbit
  have hcases : x / 2 ^ e = 0 ∨ x / 2 ^ e = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv)
  rcases hcases with h | h
  · exact (Nat.div_eq_zero_iff (a := x) (b := 2 ^ e)).mp h |>.elim
      (fun h' => absurd h' (Nat.ne_of_gt hp)) id
  · rw [h] at hne
    exact absurd rfl hne

/-- Sumar `2^e` cuando el bit `e` de `x` es 0 no produce acarreo. -/
theorem testBit_add_two_pow (x e : Nat) (hx : x.testBit e = false) :
    ∀ j, (x + 2 ^ e).testBit j = (if j = e then true else x.testBit j) := by
  intro j
  have hp1 : 0 < 2 ^ (e + 1) := Nat.pow_pos (by decide : 0 < 2)
  have hp : 0 < 2 ^ e := Nat.pow_pos (by decide : 0 < 2)
  have hxeq : x = 2 ^ (e + 1) * (x / 2 ^ (e + 1)) + x % 2 ^ (e + 1) :=
    (Nat.div_add_mod x (2 ^ (e + 1))).symm
  have hrlt : x % 2 ^ (e + 1) < 2 ^ (e + 1) := Nat.mod_lt _ hp1
  have hrbit : (x % 2 ^ (e + 1)).testBit e = false := by
    rw [Nat.testBit_mod_two_pow]
    simp [hx]
  have hrlte : x % 2 ^ (e + 1) < 2 ^ e :=
    lt_two_pow_of_testBit_false _ _ hrlt hrbit
  have hb_lt : x % 2 ^ (e + 1) + 2 ^ e < 2 ^ (e + 1) := by
    calc x % 2 ^ (e + 1) + 2 ^ e < 2 ^ e + 2 ^ e := Nat.add_lt_add_right hrlte (2 ^ e)
      _ = 2 ^ e * 2 := (Nat.mul_two _).symm
      _ = 2 ^ (e + 1) := (Nat.pow_succ 2 e).symm
  have hsplit : x + 2 ^ e = 2 ^ (e + 1) * (x / 2 ^ (e + 1)) + (x % 2 ^ (e + 1) + 2 ^ e) := by
    have h := congrArg (fun t => t + 2 ^ e) hxeq
    rw [Nat.add_assoc] at h
    exact h
  have hx_bit : x.testBit j =
      (if j < e + 1 then (x % 2 ^ (e + 1)).testBit j
       else (x / 2 ^ (e + 1)).testBit (j - (e + 1))) := by
    conv => lhs; rw [hxeq]
    rw [Nat.testBit_two_pow_mul_add _ hrlt j]
  have hsum_bit : (x + 2 ^ e).testBit j =
      (if j < e + 1 then (x % 2 ^ (e + 1) + 2 ^ e).testBit j
       else (x / 2 ^ (e + 1)).testBit (j - (e + 1))) := by
    rw [hsplit, Nat.testBit_two_pow_mul_add _ hb_lt j]
  have hsum2 : (x % 2 ^ (e + 1) + 2 ^ e).testBit j =
      (if j < e then (x % 2 ^ (e + 1)).testBit j
       else (1 : Nat).testBit (j - e)) := by
    have hreq : x % 2 ^ (e + 1) + 2 ^ e = 2 ^ e * 1 + x % 2 ^ (e + 1) := by
      rw [Nat.mul_one, Nat.add_comm]
    rw [hreq, Nat.testBit_two_pow_mul_add _ hrlte j]
  have hr_bit : ∀ k, k < e + 1 → (x % 2 ^ (e + 1)).testBit k = x.testBit k := by
    intro k hk
    rw [Nat.testBit_mod_two_pow]
    simp [hk]
  rw [hsum_bit, hx_bit, hsum2]
  by_cases hj : j < e + 1
  · by_cases hje : j < e
    · have hne : j ≠ e := by omega
      simp [hj, hje, hr_bit j hj, hne]
    · have hje' : j = e := by omega
      simp [hje']
  · have hne : j ≠ e := by omega
    simp [hj, hne]

/-- Teorema del bit para sumas de potencias de 2 con exponentes distintos. -/
theorem testBit_powSum (l : List Nat) (h : l.Nodup) :
    ∀ j, (powSum l).testBit j = decide (j ∈ l) := by
  induction l with
  | nil =>
      intro j
      simp [powSum]
  | cons e t ih =>
      intro j
      rw [List.nodup_cons] at h
      obtain ⟨hne, hnd⟩ := h
      have ih' := ih hnd
      rw [powSum_cons]
      have hT : (powSum t).testBit e = false := by
        rw [ih' e]
        simp [hne]
      rw [Nat.add_comm (2 ^ e) (powSum t), testBit_add_two_pow _ _ hT j]
      by_cases hje : j = e
      · subst hje
        simp
      · simp [hje, ih' j, List.mem_cons]

/-! ## Cláusulas, CNF y el entero de la Ecuación SAT -/

/-- Signo de un literal: positivo (`+i`) o negativo (`-i`). -/
inductive Sign where
  | pos
  | neg

/-- Un literal es falso: `+i` si `x i = 0`, `-i` si `x i = 1`. -/
def litFalse : Sign → Bool → Bool
  | .pos, v => !v
  | .neg, v => v

/-- Conjunción booleana sobre `Fin n`. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f 0 && allFin n (fun i => f i.succ)

theorem allFin_eq_true : (n : Nat) → (f : Fin n → Bool) →
    (allFin n f = true ↔ ∀ i, f i = true)
  | 0, f => by
      constructor
      · intro _ i; exact i.elim0
      · intro _; rfl
  | n + 1, f => by
      show (f 0 && allFin n (fun i => f i.succ)) = true ↔ ∀ i : Fin (n + 1), f i = true
      rw [Bool.and_eq_true, allFin_eq_true n (fun i => f i.succ)]
      constructor
      · rintro ⟨h0, hrest⟩ i
        exact Fin.cases h0 (fun j => hrest j) i
      · intro h
        refine ⟨h 0, ?_⟩
        intro j
        exact h j.succ

/-- Una cláusula: para cada variable, un literal presente o `none` (ausente). -/
abbrev Clause (n : Nat) := Fin n → Option Sign

/-- La cláusula es falsa en `a`: todos sus literales presentes son falsos. -/
def clauseFalse {n : Nat} (C : Clause n) (a : Assignment n) : Bool :=
  allFin n (fun i => match C i with
    | none => true
    | some s => litFalse s (a i))

theorem clauseFalse_eq_true {n : Nat} (C : Clause n) (a : Assignment n) :
    clauseFalse C a = true ↔
      ∀ i : Fin n, ∀ s, C i = some s → litFalse s (a i) = true := by
  rw [clauseFalse, allFin_eq_true]
  constructor
  · intro h i s hs
    have := h i
    rw [hs] at this
    exact this
  · intro h i
    cases hCi : C i with
    | none => rfl
    | some s => exact h i s hCi

/-- Una CNF: lista de cláusulas. -/
abbrev CNF (n : Nat) := List (Clause n)

/-- `F` es falsificada por `a`: alguna cláusula de `F` es falsa en `a`. -/
def falsifies {n : Nat} (F : CNF n) (a : Assignment n) : Bool :=
  F.any (fun C => clauseFalse C a)

theorem falsifies_eq_true {n : Nat} (F : CNF n) (a : Assignment n) :
    falsifies F a = true ↔ ∃ C ∈ F, clauseFalse C a = true := by
  rw [falsifies, List.any_eq_true]

/-- Entero de la Ecuación SAT del predicado `p`:
`mask p = Σ_{a : p a} 2^{pos a}` (suma de potencias de 2 en posiciones distintas). -/
def mask (n : Nat) (p : Assignment n → Bool) : Nat :=
  powSum (((allAssignments n).filter p).map (fun a => pos a))

/-- Las posiciones de las asignaciones que satisfacen `p` son dos a dos distintas. -/
theorem nodup_mask_exponents (n : Nat) (p : Assignment n → Bool) :
    (((allAssignments n).filter p).map (fun a => pos a)).Nodup := by
  have hnd : ((allAssignments n).filter p).Nodup :=
    List.Pairwise.filter p (nodup_allAssignments n)
  exact List.Pairwise.map (fun a => pos a)
    (fun a b hne heq => hne (pos_inj n a b heq)) hnd

/-- **Ecuación SAT generalizada** (Teorema 5.1; Teorema 3.1 (b) de Conexiones):
el bit `pos a` de `mask p` es exactamente `p a`. -/
theorem mask_testBit (n : Nat) (p : Assignment n → Bool) (a : Assignment n) :
    (mask n p).testBit (pos a) = p a := by
  have hbit := testBit_powSum (((allAssignments n).filter p).map (fun a => pos a))
    (nodup_mask_exponents n p) (pos a)
  rw [mask, hbit]
  have hmem_iff : (pos a ∈ ((allAssignments n).filter p).map (fun a => pos a)) ↔ p a = true := by
    rw [List.mem_map]
    constructor
    · rintro ⟨a', ha', hpa'⟩
      rw [List.mem_filter] at ha'
      have h : a' = a := pos_inj n a' a hpa'
      rw [h] at ha'
      exact ha'.2
    · intro hpa
      exact ⟨a, List.mem_filter.mpr ⟨mem_allAssignments n a, hpa⟩, rfl⟩
  cases hpa : p a
  · have hnot : ¬ (pos a ∈ ((allAssignments n).filter p).map (fun a => pos a)) := by
      rw [hmem_iff]
      simp [hpa]
    rw [decide_eq_false_iff_not.mpr hnot]
  · rw [decide_eq_true_eq.mpr (hmem_iff.mpr hpa)]

/-- El entero `mask p` determina la tabla de verdad de `p` (unicidad). -/
theorem mask_inj (n : Nat) (p q : Assignment n → Bool) (h : mask n p = mask n q) :
    ∀ a, p a = q a := by
  intro a
  rw [← mask_testBit n p a, h, mask_testBit n q a]

/-- Caso CNF: el bit `pos a` del entero de la Ecuación SAT de `F` es 1 sii `a`
falsifica `F`. -/
theorem satEquation_bit {n : Nat} (F : CNF n) (a : Assignment n) :
    (mask n (falsifies F)).testBit (pos a) = falsifies F a :=
  mask_testBit n (falsifies F) a

/-! ## Peso de Hamming de la máscara y conteo de modelos (Teorema 3.1 (c)(d)) -/

/-- Peso de Hamming: número de bits iguales a 1 de `x`. Basta contar los bits
`0, …, x` porque por encima de `x` todos los bits son 0. -/
def popcnt (x : Nat) : Nat :=
  List.countP (fun j => x.testBit j) (List.range (x + 1))

/-- Número de asignaciones que satisfacen el predicado `p` (la `#SAT` de `p`). -/
def satCount (n : Nat) (p : Assignment n → Bool) : Nat :=
  ((allAssignments n).filter p).length

/-- `r e N`: todo `e < 2^e`. -/
theorem lt_two_pow_self : (e : Nat) → e < 2 ^ e
  | 0 => by decide
  | e + 1 => by
      have ih := lt_two_pow_self e
      have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- `2^e` es un sumando de `powSum l` cuando `e ∈ l`. -/
theorem pow_le_powSum (l : List Nat) (e : Nat) (h : e ∈ l) : 2 ^ e ≤ powSum l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
      rw [powSum_cons]
      cases List.mem_cons.mp h with
      | inl he => subst he; exact Nat.le_add_right _ _
      | inr ht => exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)

/-- `countP` de una disyunción disjunta es la suma de los `countP`. -/
theorem countP_or_disjoint (p q : Nat → Bool)
    (h : ∀ a, ¬ (p a = true ∧ q a = true)) :
    ∀ l : List Nat, List.countP (fun a => p a || q a) l = List.countP p l + List.countP q l := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : (if (p a || q a) = true then 1 else 0)
              = (if p a = true then 1 else 0) + (if q a = true then 1 else 0) := by
        have hdisj := h a
        cases hp : p a <;> cases hq : q a <;> simp_all
      rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
      omega

/-- En `range N` hay exactamente un `e` si `e < N`, y ninguno si no. -/
theorem countP_range_eq (e : Nat) : (N : Nat) →
    List.countP (fun j => decide (j = e)) (List.range N) = (if e < N then 1 else 0)
  | 0 => by simp [List.range_zero]
  | N + 1 => by
      have hlast : List.countP (fun j => decide (j = e)) [N] = (if N = e then 1 else 0) := by
        rw [List.countP_cons, List.countP_nil]
        simp
      rw [List.range_succ, List.countP_append, countP_range_eq e N, hlast]
      by_cases h1 : e < N
      · have h2 : ¬ (N = e) := by omega
        have h3 : e < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = e
        · have h3 : e < N + 1 := by omega
          simp [h2]
        · have h3 : ¬ (e < N + 1) := by omega
          simp [h1, h2, h3]

/-- Contar en `range N` la pertenencia a una lista sin repeticiones equivale a
contar los elementos de la lista que caen en el rango. -/
theorem countP_mem_range (l : List Nat) (hl : l.Nodup) :
    ∀ N : Nat, List.countP (fun j => decide (j ∈ l)) (List.range N)
      = (l.filter (fun e => decide (e < N))).length := by
  induction l with
  | nil => intro N; simp
  | cons e t ih =>
      rw [List.nodup_cons] at hl
      obtain ⟨hne, hnd⟩ := hl
      intro N
      have hfun : (fun j : Nat => decide (j ∈ e :: t))
          = (fun j => decide (j = e) || decide (j ∈ t)) := by
        funext j
        simp [List.mem_cons]
      rw [hfun]
      have hdisj : ∀ a : Nat, ¬ ((fun j => decide (j = e)) a = true ∧
          (fun j => decide (j ∈ t)) a = true) := by
        intro a ha
        have h1 : a = e := of_decide_eq_true ha.1
        have h2 : a ∈ t := of_decide_eq_true ha.2
        exact hne (h1 ▸ h2)
      rw [countP_or_disjoint _ _ hdisj (List.range N), countP_range_eq e N, ih hnd N]
      by_cases hN : e < N
      · have hf : List.filter (fun e' => decide (e' < N)) (e :: t)
            = e :: List.filter (fun e' => decide (e' < N)) t :=
          List.filter_cons_of_pos (by simp [hN])
        rw [hf, List.length_cons]
        simp [hN]
        omega
      · have hf : List.filter (fun e' => decide (e' < N)) (e :: t)
            = List.filter (fun e' => decide (e' < N)) t :=
          List.filter_cons_of_neg (by simp [hN])
        rw [hf]
        simp [hN]

/-- Filtrar por `· < N` no quita nada si todos los elementos cumplen `· < N`. -/
theorem filter_lt_eq_self (l : List Nat) (N : Nat) (h : ∀ e ∈ l, e < N) :
    l.filter (fun e => decide (e < N)) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.filter_cons_of_pos (p := fun e => decide (e < N)) (by simp [h a (by simp)])]
      rw [ih (fun e he => h e (by simp [he]))]

/-- **Peso de Hamming de una suma de potencias de 2 sin acarreo**: el número de
bits a 1 es el número de sumandos. -/
theorem popcnt_powSum (l : List Nat) (hl : l.Nodup) : popcnt (powSum l) = l.length := by
  rw [popcnt]
  have hbit : (fun j : Nat => (powSum l).testBit j) = (fun j => decide (j ∈ l)) :=
    funext (testBit_powSum l hl)
  rw [hbit, countP_mem_range l hl (powSum l + 1)]
  rw [filter_lt_eq_self l (powSum l + 1) (fun e he => by
    have h1 : 2 ^ e ≤ powSum l := pow_le_powSum l e he
    have h2 : e < 2 ^ e := lt_two_pow_self e
    omega)]

/-- **Thm 3.1 (c)**: el peso de Hamming de `mask p` es el número de asignaciones
que satisfacen `p`. -/
theorem popcnt_mask (n : Nat) (p : Assignment n → Bool) :
    popcnt (mask n p) = satCount n p := by
  have h := popcnt_powSum (((allAssignments n).filter p).map (fun a => pos a))
    (nodup_mask_exponents n p)
  show popcnt (powSum (((allAssignments n).filter p).map (fun a => pos a)))
    = ((allAssignments n).filter p).length
  rw [h, List.length_map]

/-- La enumeración de asignaciones tiene longitud `2^n`. -/
theorem length_allAssignments : (n : Nat) → (allAssignments n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      show (((allAssignments n).map (consAssign false))
            ++ ((allAssignments n).map (consAssign true))).length = 2 ^ (n + 1)
      rw [List.length_append, List.length_map, List.length_map, length_allAssignments n,
        Nat.pow_succ, Nat.mul_two]

/-- Thm 3.1 (d), forma de complemento: `#SAT(p) + #Fals(p) = 2^n`. -/
theorem satCount_add_complement {n : Nat} (p : Assignment n → Bool) :
    satCount n (fun a => !p a) + satCount n p = 2 ^ n := by
  rw [satCount, satCount, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
    ← length_allAssignments n, Nat.add_comm]
  exact (List.length_eq_countP_add_countP p).symm

/-- **Thm 3.1 (d)**: `#SAT(F) + popcnt S(F) = 2^n`, con `S(F) = mask (falsifies F)`. -/
theorem satCount_add_popcnt {n : Nat} (F : CNF n) :
    satCount n (fun a => !falsifies F a) + popcnt (mask n (falsifies F)) = 2 ^ n := by
  rw [popcnt_mask n (falsifies F)]
  exact satCount_add_complement (falsifies F)

/-- **Thm 3.1 (d)**, forma de resta: `#SAT(F) = 2^n − popcnt S(F)`. -/
theorem satCount_eq_sub {n : Nat} (F : CNF n) :
    satCount n (fun a => !falsifies F a) = 2 ^ n - popcnt (mask n (falsifies F)) := by
  have h := satCount_add_popcnt F
  omega

/-! ## Disyunción y dualidad acarreo–disyunción (Thm 3.1(b), Thm 4.1) -/

/-- Caracteriza cualquier bit de `mask p`: es 1 sii alguna asignación que
satisface `p` tiene posición `j`. -/
theorem mask_testBit_exists (n : Nat) (p : Assignment n → Bool) (j : Nat) :
    (mask n p).testBit j = true ↔ ∃ a : Assignment n, pos a = j ∧ p a = true := by
  rw [mask, testBit_powSum (((allAssignments n).filter p).map (fun a => pos a))
    (nodup_mask_exponents n p) j]
  constructor
  · intro h
    have hmem : j ∈ ((allAssignments n).filter p).map (fun a => pos a) := of_decide_eq_true h
    rw [List.mem_map] at hmem
    obtain ⟨a, ha, hpa⟩ := hmem
    rw [List.mem_filter] at ha
    exact ⟨a, hpa, ha.2⟩
  · rintro ⟨a, rfl, hpa⟩
    have hmem : pos a ∈ ((allAssignments n).filter p).map (fun a => pos a) :=
      List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨mem_allAssignments n a, hpa⟩, rfl⟩
    exact decide_eq_true hmem

/-- Dos booleanos son iguales si tienen el mismo valor de verdad. -/
theorem bool_eq_of_iff {a b : Bool} (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- **Thm 3.1 (b)**: la máscara de una disyunción es el OR bit a bit de las
máscaras. -/
theorem mask_or (n : Nat) (p q : Assignment n → Bool) :
    (mask n p ||| mask n q) = mask n (fun a => p a || q a) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or]
  apply bool_eq_of_iff
  rw [Bool.or_eq_true, mask_testBit_exists n p j, mask_testBit_exists n q j,
    mask_testBit_exists n (fun a => p a || q a) j]
  constructor
  · rintro (⟨a, hpa, hp⟩ | ⟨a, hpa, hq⟩)
    · exact ⟨a, hpa, by simp [hp]⟩
    · exact ⟨a, hpa, by simp [hq]⟩
  · rintro ⟨a, hpa, hp⟩
    rw [Bool.or_eq_true] at hp
    rcases hp with hp | hq
    · exact Or.inl ⟨a, hpa, hp⟩
    · exact Or.inr ⟨a, hpa, hq⟩

/-- OR bit a bit de las potencias `2^e` de una lista de exponentes. -/
def orPow : List Nat → Nat
  | [] => 0
  | e :: t => 2 ^ e ||| orPow t

theorem orPow_testBit (l : List Nat) (j : Nat) :
    (orPow l).testBit j = decide (j ∈ l) := by
  induction l with
  | nil => simp [orPow]
  | cons e t ih =>
      rw [orPow, Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases h : j = e
      · subst h; simp
      · have hn : e ≠ j := fun he => h he.symm
        simp [h, hn, List.mem_cons]

/-- El OR de potencias nunca supera a la suma. -/
theorem orPow_le_powSum : (l : List Nat) → orPow l ≤ powSum l
  | [] => by simp [orPow]
  | e :: t => by
      show 2 ^ e ||| orPow t ≤ 2 ^ e + powSum t
      have h1 : 2 ^ e ||| orPow t ≤ 2 ^ e + orPow t := Nat.or_le_add
      have h2 : orPow t ≤ powSum t := orPow_le_powSum t
      omega

/-- Sumar `2^e` cuando el bit `e` es 0 es lo mismo que hacer OR con `2^e`. -/
theorem add_two_pow_eq_or (x e : Nat) (hx : x.testBit e = false) :
    2 ^ e + x = 2 ^ e ||| x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.add_comm, testBit_add_two_pow x e hx j]
  by_cases h : j = e
  · subst h; simp
  · have hn : e ≠ j := fun he => h he.symm
    simp [h, hn]

/-- Si `e ∈ t`, el OR con `2^e` no aporta nada. -/
theorem orPow_cons_of_mem {e : Nat} {t : List Nat} (h : e ∈ t) :
    orPow (e :: t) = orPow t := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [orPow, Nat.testBit_or, Nat.testBit_two_pow, orPow_testBit]
  by_cases hje : j = e
  · subst hje; simp [h]
  · have hje' : e ≠ j := fun he => hje he.symm
    simp [hje']

/-- **Thm 4.1 (dualidad acarreo–disyunción)**: la suma aritmética de las
potencias coincide con su OR bit a bit sii los exponentes son dos a dos
distintos (no hay acarreo). -/
theorem powSum_eq_orPow_iff (l : List Nat) : powSum l = orPow l ↔ l.Nodup := by
  induction l with
  | nil => simp [powSum, orPow]
  | cons e t ih =>
      rw [List.nodup_cons]
      by_cases he : e ∈ t
      · have hgt : orPow (e :: t) < powSum (e :: t) := by
          rw [orPow_cons_of_mem he, powSum_cons]
          have h1 : orPow t ≤ powSum t := orPow_le_powSum t
          have h2 : 0 < 2 ^ e := Nat.pow_pos (by decide)
          omega
        constructor
        · intro h
          rw [h] at hgt
          exact absurd hgt (Nat.lt_irrefl _)
        · intro hnd
          exact absurd he hnd.1
      · have hbit : (orPow t).testBit e = false := by
          rw [orPow_testBit]; simp [he]
        have hadd : 2 ^ e + orPow t = 2 ^ e ||| orPow t := add_two_pow_eq_or (orPow t) e hbit
        constructor
        · intro h
          have hh : 2 ^ e + powSum t = 2 ^ e ||| orPow t := by
            rw [← powSum_cons]; exact h
          have h' : 2 ^ e + powSum t = 2 ^ e + orPow t := hh.trans hadd.symm
          have hpt : powSum t = orPow t := Nat.add_left_cancel h'
          exact ⟨he, ih.mp hpt⟩
        · intro hnd
          rw [powSum_cons, ih.mpr hnd.2, orPow, hadd]

/-- La máscara del predicado siempre falso es 0. -/
theorem mask_false (n : Nat) : mask n (fun _ => false) = 0 := by
  have hnil : (List.filter (fun a : Assignment n => false) (allAssignments n)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a _ h
    exact absurd h (by simp)
  show powSum (((allAssignments n).filter (fun _ => false)).map (fun a => pos a)) = 0
  rw [hnil]
  rfl

/-- **Thm 3.1 (b), Cor 3.2 (forma OR)**: la máscara de la CNF es el OR bit a bit
de las máscaras de sus cláusulas. -/
theorem mask_falsifies {n : Nat} : (F : CNF n) →
    mask n (falsifies F) = F.foldr (fun C acc => mask n (clauseFalse C) ||| acc) 0
  | [] => by
      show mask n (fun _ => false) = 0
      exact mask_false n
  | C :: F => by
      have h : falsifies (C :: F) = fun a => clauseFalse C a || falsifies F a := rfl
      rw [h, ← mask_or n (clauseFalse C) (falsifies F), mask_falsifies F]
      rfl

/-! ## Ejemplos del artículo (§6), verificados por evaluación -/

/-- Cláusula sobre 3 variables: `mk3 a b c` tiene `a` en x1, `b` en x2, `c` en x3. -/
def mk3 (a b c : Option Sign) : Clause 3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

/-- §6.1: `F = (x1 ∨ x2 ∨ ¬x3) ∧ (¬x1 ∨ x2 ∨ x3)` tiene `S = 18`. -/
example : mask 3 (falsifies [mk3 (some .pos) (some .pos) (some .neg),
                             mk3 (some .neg) (some .pos) (some .pos)]) = 18 := by
  decide

/-- §6.2: `C = (x1 ∨ ¬x2)` con x3 ausente tiene `S = 12`. -/
example : mask 3 (falsifies [mk3 (some .pos) (some .neg) none]) = 12 := by
  decide

/-- §6.3: `F = (x1 ∨ ¬x2) ∧ (¬x1 ∨ x2 ∨ x3)` tiene `S = 28`. -/
example : mask 3 (falsifies [mk3 (some .pos) (some .neg) none,
                             mk3 (some .neg) (some .pos) (some .pos)]) = 28 := by
  decide

/-- Thm 3.1 (c)(d) en §6.1: `S = 18 = 2^4 + 2^1` tiene 2 bits a 1, así que hay 2
asignaciones que falsifican `F` y `#SAT = 8 − 2 = 6`. -/
example : popcnt 18 = 2 ∧
    satCount 3 (falsifies [mk3 (some .pos) (some .pos) (some .neg),
                           mk3 (some .neg) (some .pos) (some .pos)]) = 2 ∧
    satCount 3 (fun a => !falsifies [mk3 (some .pos) (some .pos) (some .neg),
                                     mk3 (some .neg) (some .pos) (some .pos)] a) = 6 := by
  decide

/-- Thm 3.1 (c)(d) en §6.2: `S = 12 = 2^3 + 2^2`, `#SAT = 8 − 2 = 6`. -/
example : popcnt 12 = 2 ∧ satCount 3 (falsifies [mk3 (some .pos) (some .neg) none]) = 2 ∧
    satCount 3 (fun a => !falsifies [mk3 (some .pos) (some .neg) none] a) = 6 := by
  decide

/-- Thm 3.1 (c)(d) en §6.3: `S = 28 = 2^4 + 2^3 + 2^2`, `#SAT = 8 − 3 = 5`. -/
example : popcnt 28 = 3 ∧
    satCount 3 (falsifies [mk3 (some .pos) (some .neg) none,
                           mk3 (some .neg) (some .pos) (some .pos)]) = 3 ∧
    satCount 3 (fun a => !falsifies [mk3 (some .pos) (some .neg) none,
                                     mk3 (some .neg) (some .pos) (some .pos)] a) = 5 := by
  decide

/-- Thm 3.1 (b) en §6.1: la máscara de la CNF es el OR bit a bit de las máscaras
de sus cláusulas (`S = 18`). -/
example : (mask 3 (clauseFalse (mk3 (some .pos) (some .pos) (some .neg)))
      ||| mask 3 (clauseFalse (mk3 (some .neg) (some .pos) (some .pos)))) = 18 := by
  decide

/-- Thm 4.1: sin acarreo `powSum [0,1] = 3 = orPow [0,1]`; con el exponente
repetido el acarreo rompe la igualdad: `powSum [0,0] = 2 ≠ 1 = orPow [0,0]`. -/
example : powSum [0, 1] = orPow [0, 1] ∧ powSum [0, 0] ≠ orPow [0, 0] := by
  decide

end Riveros.SAT
