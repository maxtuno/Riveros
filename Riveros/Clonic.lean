import Riveros.SATEquation

/-!
# Computación clónica: masas exactas, moneda y ronda darwiniana

Formaliza la parte finitaria exacta de «Computación Clónica — Teoría,
verificación e implementación»: la codificación de una distribución por sus
masas enteras (`condición de precisión`: `ν(x) = c_x / D`), el selector
binario, la ronda darwiniana, la mayoría de tres y la iteración de la ronda.

Todo se enuncia sin denominadores: si `w : Assignment n → Nat` son las masas,
la probabilidad de un evento `A` es `massW w A / totW w`, y los teoremas dan
identidades enteras exactas entre los recuentos. Las enumeraciones
`allAssignments` y sus lemas (`mem_allAssignments`, `nodup_allAssignments`,
`length_allAssignments`) se reutilizan de `Riveros.SATEquation`.
-/

namespace Riveros.Clonic

open Riveros.SAT

/-! ## 1. Masas enteras sobre listas de datos ponderados -/

/-- Masa total de una lista de datos ponderados. -/
def totList {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + totList w xs

/-- Masa de un evento `A` en una lista de datos ponderados. -/
def massList {α : Type} (w : α → Nat) (A : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if A x then w x else 0) + massList w A xs

theorem totList_cons {α : Type} (w : α → Nat) (x : α) (xs : List α) :
    totList w (x :: xs) = w x + totList w xs := rfl

theorem massList_cons {α : Type} (w : α → Nat) (A : α → Bool) (x : α) (xs : List α) :
    massList w A (x :: xs) = (if A x then w x else 0) + massList w A xs := rfl

/-- La masa de un evento no excede la masa total (probabilidad `≤ 1`). -/
theorem massList_le_totList {α : Type} (w : α → Nat) :
    (l : List α) → (A : α → Bool) → massList w A l ≤ totList w l
  | [], _ => Nat.le_refl 0
  | x :: xs, A => by
    rw [totList_cons, massList_cons]
    have ih := massList_le_totList w xs A
    cases h : A x <;> simp_all <;> omega

/-- La masa del evento universal es la masa total. -/
theorem massList_true {α : Type} (w : α → Nat) :
    (l : List α) → massList w (fun _ => true) l = totList w l
  | [] => rfl
  | x :: xs => by
    rw [totList_cons, massList_cons]
    have ih := massList_true w xs
    simp_all

/-- Un evento y su complementario reparten la masa total. -/
theorem massList_compl {α : Type} (w : α → Nat) (A : α → Bool) :
    (l : List α) → massList w A l + massList w (fun x => !A x) l = totList w l
  | [] => rfl
  | x :: xs => by
    rw [totList_cons, massList_cons w A x xs, massList_cons w (fun x => !A x) x xs]
    have ih := massList_compl w A xs
    cases h : A x <;> simp_all <;> omega

/-- Con pesos todos iguales a `1`, la masa total es la longitud. -/
theorem totList_one {α : Type} (l : List α) :
    totList (fun _ : α => (1 : Nat)) l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [totList_cons, ih, List.length_cons]; omega

/-- Con pesos todos iguales a `1`, la masa de un evento es su recuento. -/
theorem massList_one {α : Type} (A : α → Bool) :
    (l : List α) → massList (fun _ : α => (1 : Nat)) A l = l.countP A
  | [] => rfl
  | x :: xs => by
    rw [massList_cons, massList_one A xs, List.countP_cons]
    cases h : A x <;> simp_all <;> omega

/-! ## 2. Recuentos exactos de la moneda clónica -/

/-- *Selector binario* (documento, «Selector binario»): con `a` masa en el
suceso y `d` fuera, la ronda vale 1 en `a·(a+d)` pares por la primera copia y
en `d·a` por la segunda; el total es `2ad + a²`, o sea `2p - p²`. -/
theorem selector_count (a d : Nat) :
    a * (a + d) + d * a = 2 * (a * d) + a * a := by
  rw [Nat.mul_add, Nat.mul_comm d a]
  omega

/-- *Ronda darwiniana* (documento, «Iteración y eventos raros»): éxito y
fracaso reparten los `(a+d)²` pares ordenados. -/
theorem darwin_total (a d : Nat) :
    (2 * (a * d) + a * a) + d * d = (a + d) * (a + d) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a]
  omega

/-- La ronda multiplica el éxito por `2d + a`: la probabilidad va de `a/(a+d)`
a `2p - p² = a(2d+a)/(a+d)²`. -/
theorem darwin_success_mul (a d : Nat) :
    2 * (a * d) + a * a = a * (2 * d + a) := by
  rw [Nat.mul_add, Nat.mul_comm a (2 * d), Nat.mul_assoc, Nat.mul_comm d a]

/-- *Mayoría de tres* (documento, «Mayoría impar»): el recuento de éxito sobre
el cubo de pesos `(a,d)` es `a³ + 3a²d`, y `3a²(a+d) = (a³ + 3a²d) + 2a³`,
es decir `M₃(p) = 3p² - 2p³`. -/
theorem maj3_count (a d : Nat) :
    3 * (a * a * (a + d)) = (a * a * a + 3 * (a * a * d)) + 2 * (a * a * a) := by
  have h1 : a * a * (a + d) = a * a * a + a * a * d := Nat.mul_add (a * a) a d
  have h2 : 3 * (a * a * a + a * a * d) = 3 * (a * a * a) + 3 * (a * a * d) :=
    Nat.mul_add 3 (a * a * a) (a * a * d)
  rw [h1, h2]
  omega

/-! ## 3. Iteración de la ronda darwiniana -/

/-- Recuento de fracaso tras `t` rondas darwinianas: cada ronda lo eleva al
cuadrado. -/
def failIter (d : Nat) : Nat → Nat
  | 0 => d
  | t + 1 => failIter d t * failIter d t

/-- *Iteración exacta* (documento, «Iteración y eventos raros»): el fracaso se
eleva a `2^t`, `d_t = d₀^(2^t)`. -/
theorem failIter_eq (d : Nat) : (t : Nat) → failIter d t = d ^ (2 ^ t)
  | 0 => by
    show d = d ^ (2 ^ 0)
    simp
  | t + 1 => by
    show failIter d t * failIter d t = d ^ (2 ^ (t + 1))
    rw [failIter_eq d t]
    have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.two_mul]
    rw [h2, Nat.pow_add]

/-- Monotonía de la potenciación en la base. -/
theorem pow_le_pow_of_le (a b : Nat) (h : a ≤ b) : (n : Nat) → a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (pow_le_pow_of_le a b h n) h

/-- Recuento de éxito tras `t` rondas sobre el total `(a+d)^(2^t)`. -/
def succIter (a d : Nat) (t : Nat) : Nat := (a + d) ^ (2 ^ t) - failIter d t

/-- El éxito y el fracaso tras `t` rondas reparten `(a+d)^(2^t)`: la
probabilidad es `1 - (d/(a+d))^(2^t)`. -/
theorem succIter_add (a d t : Nat) :
    succIter a d t + failIter d t = (a + d) ^ (2 ^ t) := by
  show (a + d) ^ (2 ^ t) - failIter d t + failIter d t = (a + d) ^ (2 ^ t)
  rw [failIter_eq d t]
  exact Nat.sub_add_cancel (pow_le_pow_of_le d (a + d) (Nat.le_add_left d a) (2 ^ t))

/-! ## 4. Distribuciones sobre `Assignment n` -/

/-- Masa total de una distribución sobre `Assignment n`. -/
def totW {n : Nat} (w : Assignment n → Nat) : Nat := totList w (allAssignments n)

/-- Masa de un evento `A` sobre `Assignment n`. -/
def massW {n : Nat} (w : Assignment n → Nat) (A : Assignment n → Bool) : Nat :=
  massList w A (allAssignments n)

/-- Probabilidad `≤ 1` en forma de recuentos. -/
theorem massW_le_totW {n : Nat} (w : Assignment n → Nat) (A : Assignment n → Bool) :
    massW w A ≤ totW w :=
  massList_le_totList w (allAssignments n) A

/-- El evento universal tiene masa total. -/
theorem massW_true {n : Nat} (w : Assignment n → Nat) :
    massW w (fun _ => true) = totW w :=
  massList_true w (allAssignments n)

/-- Un evento y su complementario reparten la masa total. -/
theorem massW_compl {n : Nat} (w : Assignment n → Nat) (A : Assignment n → Bool) :
    massW w A + massW w (fun x => !A x) = totW w :=
  massList_compl w A (allAssignments n)

/-- La ley uniforme sobre `Assignment n` tiene masa total `2^n`. -/
theorem totW_one (n : Nat) : totW (n := n) (fun _ => 1) = 2 ^ n := by
  show totList (fun _ : Assignment n => (1 : Nat)) (allAssignments n) = 2 ^ n
  rw [totList_one, length_allAssignments]

/-- Con la ley uniforme, la masa de un evento es el recuento `satCount`. -/
theorem massW_one {n : Nat} (A : Assignment n → Bool) :
    massW (n := n) (fun _ => 1) A = satCount n A := by
  show massList (fun _ : Assignment n => (1 : Nat)) A (allAssignments n) = satCount n A
  rw [massList_one A (allAssignments n), satCount, List.countP_eq_length_filter]

/-! ## 5. Pushforward: reparto por fibras -/

theorem sum_map_add {α : Type} (l : List α) (a b : α → Nat) :
    (l.map (fun x => a x + b x)).sum = (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

theorem sum_map_zero {α : Type} (l : List α) (f : α → Nat) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp), Nat.zero_add]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem sum_map_one {α : Type} (l : List α) :
    (l.map (fun _ : α => (1 : Nat))).sum = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; omega

/-- Sumar `1` sobre los elementos que cumplen `p` es contar. -/
theorem sum_ite_countP {α : Type} (p : α → Bool) (l : List α) :
    (l.map (fun x => if p x then 1 else 0)).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    cases h : p x <;> simp <;> omega

/-- En una lista sin repeticiones, si `x` es el único elemento con `p`
verdadero, el recuento es `1`. -/
theorem countP_eq_one_of_nodup {α : Type} {p : α → Bool} :
    (l : List α) → {x : α} → l.Nodup → x ∈ l → p x = true →
    (∀ y, y ∈ l → p y = true → y = x) → l.countP p = 1 := by
  intro l
  induction l with
  | nil => intro x _ hx; exact absurd hx (List.not_mem_nil)
  | cons a as ih =>
    intro x hnd hx hp huniq
    have hnd' : as.Nodup := (List.nodup_cons.mp hnd).2
    have hb : a ∉ as := (List.nodup_cons.mp hnd).1
    cases hpa : p a
    · have hxa : x ≠ a := by
        intro h; rw [h] at hp; rw [hpa] at hp; exact Bool.noConfusion hp
      have hxas : x ∈ as := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h hxa
        · exact h
      rw [List.countP_cons, hpa]
      exact ih hnd' hxas hp (fun y hy hpy => huniq y (List.mem_cons_of_mem a hy) hpy)
    · have hax : a = x := huniq a (by simp) hpa
      have hz : as.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        cases hpy : p y
        · simp
        · have hyx : y = x := huniq y (List.mem_cons_of_mem a hy) hpy
          have hya : y = a := by rw [hyx, ← hax]
          rw [hya] at hy
          exact absurd hy hb
      rw [List.countP_cons, hpa, hz]
      rfl

/-! ### Fibras y pushforward -/

/-- Masa de la fibra de la etiqueta `f` sobre `t`. La etiqueta es numérica
(`Nat`), de modo que la igualdad de etiquetas es decidible sin `DecidableEq`
en el tipo de los datos. -/
def fiberList {α : Type} (w : α → Nat) (f : α → Nat) (t : Nat) (l : List α) : Nat :=
  massList w (fun x => decide (f x = t)) l

/-- En una lista sin repeticiones de etiquetas, cada etiqueta aporta `w` a lo
sumo una vez. -/
theorem sum_ite_eq_of_nodup (a : Nat) (w : Nat) :
    (ts : List Nat) → ts.Nodup →
    (ts.map (fun t => if a = t then w else 0)).sum = if a ∈ ts then w else 0 := by
  intro ts
  induction ts with
  | nil => intro _; simp
  | cons b bs ih =>
    intro hnd
    have hb : b ∉ bs := (List.nodup_cons.mp hnd).1
    have hnd' : bs.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hab : a = b
    · subst hab
      have hz : (bs.map (fun t => if a = t then w else 0)).sum = 0 := by
        apply sum_map_zero
        intro t ht
        have hne : ¬ (a = t) := fun h => hb (h ▸ ht)
        simp [hne]
      rw [List.map_cons, List.sum_cons]
      simp [hz]
    · rw [List.map_cons, List.sum_cons]
      simp [hab, ih hnd']

/-- *Pushforward normalizado* (documento, «Pushforward y selección
condicionada»): si `ts` es una lista sin repeticiones de etiquetas que contiene
todas las imágenes `f x`, las masas de las fibras suman la masa total. -/
theorem sum_fiberList {α : Type} (w : α → Nat) (f : α → Nat) :
    (l : List α) → (ts : List Nat) → ts.Nodup → (∀ x ∈ l, f x ∈ ts) →
    (ts.map (fun t => fiberList w f t l)).sum = totList w l := by
  intro l
  induction l with
  | nil =>
    intro ts _ _
    apply sum_map_zero
    intro t _
    rfl
  | cons x xs ih =>
    intro ts hnd hcov
    have hcovx : f x ∈ ts := hcov x (by simp)
    have hstep : ∀ t ∈ ts, fiberList w f t (x :: xs)
        = (if f x = t then w x else 0) + fiberList w f t xs := by
      intro t _
      show (if decide (f x = t) then w x else 0) + fiberList w f t xs = _
      by_cases h : f x = t <;> simp [h]
    rw [List.map_congr_left hstep, sum_map_add,
      sum_ite_eq_of_nodup (f x) (w x) ts hnd,
      ih ts hnd (fun y hy => hcov y (List.mem_cons_of_mem x hy))]
    rw [totList_cons]
    simp [hcovx]

/-- La masa de una fibra no excede la masa total. -/
theorem fiberList_le {α : Type} (w : α → Nat) (f : α → Nat) (t : Nat) (l : List α) :
    fiberList w f t l ≤ totList w l :=
  massList_le_totList w l (fun x => decide (f x = t))

/-- Etiqueta numérica de una asignación: su posición binaria. -/
def tag {n : Nat} (a : Assignment n) : Nat := pos a

/-- Pushforward de una distribución sobre `Assignment n` a lo largo de `f`,
indexado por la etiqueta numérica del destino. -/
def pushW {n m : Nat} (w : Assignment n → Nat) (f : Assignment n → Assignment m)
    (t : Nat) : Nat :=
  fiberList w (fun x => tag (f x)) t (allAssignments n)

/-- Las etiquetas de `allAssignments m` son distintas. -/
theorem nodup_map_tag (m : Nat) : ((allAssignments m).map tag).Nodup :=
  List.Pairwise.map tag (fun a b hne heq => hne (pos_inj m a b heq))
    (nodup_allAssignments m)

/-- *Pushforward es una distribución* (documento, «Pushforward y selección
condicionada»): la suma de las masas del pushforward sobre las etiquetas de
`allAssignments m` es la masa total. -/
theorem sum_pushW {n m : Nat} (w : Assignment n → Nat)
    (f : Assignment n → Assignment m) :
    ((allAssignments m).map (fun u => pushW w f (tag u))).sum = totW w := by
  have hcov : ∀ x ∈ allAssignments n, tag (f x) ∈ (allAssignments m).map tag :=
    fun x _ => List.mem_map.mpr ⟨f x, mem_allAssignments m (f x), rfl⟩
  have h := sum_fiberList w (fun x => tag (f x)) (allAssignments n)
    ((allAssignments m).map tag) (nodup_map_tag m) hcov
  rw [List.map_map] at h
  exact h

/-- *Selección condicionada* (documento, «Pushforward y selección
condicionada»): restringir la ley a un evento `A` anula las masas fuera de `A`
y conserva la masa del evento. -/
def condW {n : Nat} (w : Assignment n → Nat) (A : Assignment n → Bool) :
    Assignment n → Nat :=
  fun x => if A x then w x else 0

theorem totList_cond {α : Type} (w : α → Nat) (A : α → Bool) :
    (l : List α) → totList (fun x => if A x then w x else 0) l = massList w A l
  | [] => rfl
  | x :: xs => by
    rw [totList_cons, massList_cons, totList_cond w A xs]

/-- La ley condicionada a `A` tiene por masa total la masa de `A`: al
normalizar por `massW w A` se obtiene una distribución sobre `A`. -/
theorem totW_condW {n : Nat} (w : Assignment n → Nat) (A : Assignment n → Bool) :
    totW (condW w A) = massW w A :=
  totList_cond w A (allAssignments n)

/-! ## 6. Emparejamiento de hermanos -/

/-- Cabeza (bit 0) de una asignación de `n+1` bits. -/
def head {n : Nat} (u : Assignment (n + 1)) : Bool := u 0

/-- Cola (bits 1 a `n`) de una asignación de `n+1` bits. -/
def tail {n : Nat} (u : Assignment (n + 1)) : Assignment n := fun i => u i.succ

theorem head_consAssign {n : Nat} (b : Bool) (v : Assignment n) :
    head (consAssign b v) = b := rfl

theorem tail_consAssign {n : Nat} (b : Bool) (v : Assignment n) :
    tail (consAssign b v) = v := rfl

/-- Toda asignación es su cabeza seguida de su cola. -/
theorem consAssign_head_tail {n : Nat} (u : Assignment (n + 1)) :
    consAssign (head u) (tail u) = u := consAssign_eta u

/-- Una asignación de `n+1` bits queda determinada por cabeza y cola. -/
theorem consAssign_inj {n : Nat} {b b' : Bool} {v v' : Assignment n}
    (h : consAssign b v = consAssign b' v') : b = b' ∧ v = v' := by
  refine ⟨?_, ?_⟩
  · exact congrFun h 0
  · funext i
    exact congrFun h i.succ

/-- La única asignación con cola `v` y cabeza distinta de `b` es
`consAssign (!b) v`. -/
theorem sib_unique {n : Nat} {v : Assignment n} {b : Bool} {y : Assignment (n + 1)}
    (h1 : tail y = v) (h2 : head y ≠ b) : y = consAssign (!b) v := by
  have hhy : head y = !b := by
    cases hb : b <;> cases hy : head y <;> simp_all
  rw [← consAssign_head_tail y, hhy, h1]

/-- Evento de hermanos de dos clones: misma cola y cabezas distintas. -/
def sib {n : Nat} (u1 u2 : Assignment (n + 1)) : Bool :=
  decide (pos (tail u1) = pos (tail u2)) && decide (head u1 ≠ head u2)

/-- Todas las parejas ordenadas de asignaciones de `n+1` bits, es decir
`{0,1}^{n+1} × {0,1}^{n+1}`. -/
def allPairs (n : Nat) : List (Assignment (n + 1) × Assignment (n + 1)) :=
  (allAssignments (n + 1)).flatMap
    (fun u1 => (allAssignments (n + 1)).map (fun u2 => (u1, u2)))

/-- Cada clon tiene exactamente una hermana: la de la misma cola y la cabeza
contraria. -/
theorem countP_sib_row {n : Nat} (u1 : Assignment (n + 1)) :
    (allAssignments (n + 1)).countP (fun u2 => sib u1 u2) = 1 := by
  refine countP_eq_one_of_nodup (p := fun u2 => sib u1 u2) (l := allAssignments (n + 1))
    (x := consAssign (!head u1) (tail u1)) (nodup_allAssignments (n + 1))
    (mem_allAssignments _ _) ?_ ?_
  · show decide (pos (tail u1) = pos (tail (consAssign (!head u1) (tail u1))))
        && decide (head u1 ≠ head (consAssign (!head u1) (tail u1))) = true
    rw [tail_consAssign, head_consAssign]
    cases head u1 <;> simp
  · intro y _ hp
    simp only [sib, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨h1, h2⟩ := hp
    exact sib_unique (pos_inj n _ _ h1).symm h2.symm

/-- Recuento por filas: pares con primer componente fijo. -/
def rowCount {n : Nat} (P : Assignment (n + 1) × Assignment (n + 1) → Bool)
    (u1 : Assignment (n + 1)) : Nat :=
  (allAssignments (n + 1)).countP (fun u2 => P (u1, u2))

/-- Contar en `allPairs` es sumar los recuentos por fila. -/
theorem countP_allPairs {n : Nat}
    (P : Assignment (n + 1) × Assignment (n + 1) → Bool) :
    (allPairs n).countP P = ((allAssignments (n + 1)).map (rowCount P)).sum := by
  rw [allPairs, List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u1 _
  show List.countP P (List.map (fun u2 => (u1, u2)) (allAssignments (n + 1))) = rowCount P u1
  rw [List.countP_map]
  rfl

/-- *Emparejamiento de hermanos* (documento, «Emparejamiento de hermanos»): en
`{0,1}^{n+1} × {0,1}^{n+1}` hay `2^{n+1}` parejas de hermanos, de modo que la
probabilidad uniforme del evento es `2^{n+1}/2^{2(n+1)} = 2^{-(n+1)}`. -/
theorem countP_sib_total (n : Nat) :
    (allPairs n).countP (fun p => sib p.1 p.2) = 2 ^ (n + 1) := by
  rw [countP_allPairs]
  have h : ∀ u1 ∈ allAssignments (n + 1),
      rowCount (fun p : Assignment (n + 1) × Assignment (n + 1) => sib p.1 p.2) u1 = 1 :=
    fun u1 _ => countP_sib_row u1
  rw [List.map_congr_left h, sum_map_one, length_allAssignments]

/-- Para cada cola `v` hay exactamente dos asignaciones con esa cola. -/
theorem countP_pos_tail (n : Nat) (v : Assignment n) :
    (allAssignments (n + 1)).countP (fun u => decide (pos (tail u) = pos v)) = 2 := by
  show (((allAssignments n).map (consAssign false))
        ++ ((allAssignments n).map (consAssign true))).countP _ = 2
  rw [List.countP_append, List.countP_map, List.countP_map]
  show (allAssignments n).countP (fun w => decide (pos (tail (consAssign false w)) = pos v))
     + (allAssignments n).countP (fun w => decide (pos (tail (consAssign true w)) = pos v)) = 2
  have hone : ∀ b : Bool,
      (allAssignments n).countP
        (fun w => decide (pos (tail (consAssign b w)) = pos v)) = 1 := by
    intro b
    refine countP_eq_one_of_nodup
      (p := fun w => decide (pos (tail (consAssign b w)) = pos v))
      (l := allAssignments n) (x := v) (nodup_allAssignments n)
      (mem_allAssignments n v) ?_ ?_
    · show decide (pos (tail (consAssign b v)) = pos v) = true
      rw [tail_consAssign]
      simp
    · intro y _ hy
      simp only [decide_eq_true_eq] at hy
      exact pos_inj n y v hy
  rw [hone false, hone true]

/-- *Uniformidad condicionada* (documento, «Emparejamiento de hermanos»): para
cada prefijo `v`, `Pr[V₁ = v | G] = 2/2^{n+1} = 2^{-n}`, la ley uniforme en
`{0,1}^n`. -/
theorem countP_sib_tail (n : Nat) (v : Assignment n) :
    (allPairs n).countP
      (fun p => sib p.1 p.2 && decide (pos (tail p.1) = pos v)) = 2 := by
  rw [countP_allPairs]
  have h : ∀ u1 ∈ allAssignments (n + 1),
      rowCount (fun p : Assignment (n + 1) × Assignment (n + 1) =>
        sib p.1 p.2 && decide (pos (tail p.1) = pos v)) u1
      = if decide (pos (tail u1) = pos v) then 1 else 0 := by
    intro u1 _
    show (allAssignments (n + 1)).countP
      (fun u2 => sib u1 u2 && decide (pos (tail u1) = pos v)) = _
    by_cases hq : pos (tail u1) = pos v
    · have hp : decide (pos (tail u1) = pos v) = true := decide_eq_true hq
      have hfun : (fun u2 => sib u1 u2 && decide (pos (tail u1) = pos v))
          = (fun u2 => sib u1 u2) := by
        funext u2
        rw [hp]
        simp
      rw [hfun, countP_sib_row u1, hp]
      simp
    · have hp : decide (pos (tail u1) = pos v) = false := decide_eq_false hq
      rw [hp]
      have hz : (allAssignments (n + 1)).countP
          (fun u2 => sib u1 u2 && false) = 0 := by
        rw [List.countP_eq_zero]
        intro u2 _
        simp
      rw [hz]
      simp
  rw [List.map_congr_left h,
    sum_ite_countP (fun u1 => decide (pos (tail u1) = pos v)) (allAssignments (n + 1)),
    countP_pos_tail n v]

/-! ## 7. Ronda darwiniana (`def:ronda`, `lem:darwin-invariante`) -/

/-- La masa de un evento es la suma de sus indicadores ponderados. -/
theorem massW_eq_sum {n : Nat} (w : Assignment n → Nat) (A : Assignment n → Bool) :
    massW w A = ((allAssignments n).map (fun x => if A x then w x else 0)).sum := by
  have h : ∀ l : List (Assignment n),
      massList w A l = (l.map (fun x => if A x then w x else 0)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => rw [massList_cons, List.map_cons, List.sum_cons, ih]
  exact h (allAssignments n)

theorem sum_map_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h x (by simp)]
    exact congrArg (fun t => g x + t) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- Sacar un factor constante de la suma de una parte de la lista. -/
theorem sum_map_ite_mul {α : Type} (p : α → Bool) (w : α → Nat) (c : Nat) :
    (l : List α) → (l.map (fun x => if p x then w x * c else 0)).sum
      = (l.map (fun x => if p x then w x else 0)).sum * c
  | [] => by simp
  | x :: xs => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      sum_map_ite_mul p w c xs]
    by_cases h : p x = true
    · simp [h, Nat.add_mul]
    · simp [h]

theorem massW_congr {n : Nat} (w : Assignment n → Nat) {A B : Assignment n → Bool}
    (h : ∀ x, A x = B x) : massW w A = massW w B := by
  rw [massW_eq_sum, massW_eq_sum]
  apply sum_map_congr
  intro x _
  rw [h x]

theorem massW_zero_of_false {n : Nat} (w : Assignment n → Nat) {A : Assignment n → Bool}
    (h : ∀ x, A x = false) : massW w A = 0 := by
  rw [massW_eq_sum]
  apply sum_map_zero
  intro x _
  rw [h x]
  simp

/-- Una ronda darwiniana con evento `G` (documento, `def:ronda`): el peso de
`x ∈ G` se multiplica por `2T − a` (acierta el primer clon, o falla y acierta
el segundo) y el de `x ∉ G` por `T − a`. -/
def darwinW {n : Nat} (w : Assignment n → Nat) (G : Assignment n → Bool) :
    Assignment n → Nat :=
  fun x => if G x then w x * (2 * totW w - massW w G) else w x * (totW w - massW w G)

/-- Reparto de una ronda darwiniana: masas de `A ∩ G` y `A ∩ ¬G`. -/
theorem massW_darwinW {n : Nat} (w : Assignment n → Nat) (G A : Assignment n → Bool) :
    massW (darwinW w G) A
      = (2 * totW w - massW w G) * massW w (fun x => A x && G x)
        + (totW w - massW w G) * massW w (fun x => A x && !G x) := by
  rw [massW_eq_sum]
  have hpt : ∀ x : Assignment n,
      (if A x then darwinW w G x else 0)
        = (if (A x && G x) then w x * (2 * totW w - massW w G) else 0)
          + (if (A x && !G x) then w x * (totW w - massW w G) else 0) := by
    intro x
    by_cases hA : A x = true <;> by_cases hG : G x = true <;> simp [darwinW, hA, hG]
  have hstep : ((allAssignments n).map (fun x => if A x then darwinW w G x else 0)).sum
      = ((allAssignments n).map (fun x =>
          (if (A x && G x) then w x * (2 * totW w - massW w G) else 0)
            + (if (A x && !G x) then w x * (totW w - massW w G) else 0))).sum :=
    sum_map_congr (allAssignments n) _ _ (fun x _ => hpt x)
  rw [hstep, sum_map_add]
  rw [sum_map_ite_mul (fun x => A x && G x) w (2 * totW w - massW w G),
      sum_map_ite_mul (fun x => A x && !G x) w (totW w - massW w G)]
  have e1 : massW w (fun x => A x && G x)
      = ((allAssignments n).map (fun x => if (A x && G x) then w x else 0)).sum :=
    massW_eq_sum w _
  have e2 : massW w (fun x => A x && !G x)
      = ((allAssignments n).map (fun x => if (A x && !G x) then w x else 0)).sum :=
    massW_eq_sum w _
  rw [e1, e2, Nat.mul_comm (2 * totW w - massW w G), Nat.mul_comm (totW w - massW w G)]

/-- `lem:darwin-invariante` (i): `ν⁺(G) = 2p − p²`, en recuentos
`a·(2T − a)`. -/
theorem massW_darwinW_G {n : Nat} (w : Assignment n → Nat) (G : Assignment n → Bool) :
    massW (darwinW w G) G = (2 * totW w - massW w G) * massW w G := by
  rw [massW_darwinW w G G]
  have h1 : massW w (fun x => G x && G x) = massW w G :=
    massW_congr w (fun x => by cases G x <;> simp)
  have h2 : massW w (fun x => G x && !G x) = 0 :=
    massW_zero_of_false w (fun x => by cases G x <;> simp)
  rw [h1, h2]
  simp

/-- `lem:darwin-invariante` (ii): sobre `G`, la ronda multiplica todas las
masas por el mismo factor `2T − a`, de modo que la ley condicionada a `G` no
cambia. -/
theorem massW_darwinW_cond {n : Nat} (w : Assignment n → Nat) (G A : Assignment n → Bool) :
    massW (darwinW w G) (fun x => A x && G x)
      = (2 * totW w - massW w G) * massW w (fun x => A x && G x) := by
  rw [massW_darwinW w G (fun x => A x && G x)]
  have h1 : massW w (fun x => (A x && G x) && G x) = massW w (fun x => A x && G x) :=
    massW_congr w (fun x => by cases A x <;> cases G x <;> simp)
  have h2 : massW w (fun x => (A x && G x) && !G x) = 0 :=
    massW_zero_of_false w (fun x => by cases A x <;> cases G x <;> simp)
  rw [h1, h2]
  simp

/-- El fracaso tras una ronda es `(T − a)²`: la probabilidad de fallar se eleva
al cuadrado. -/
theorem massW_darwinW_fail {n : Nat} (w : Assignment n → Nat) (G : Assignment n → Bool) :
    massW (darwinW w G) (fun x => !G x)
      = (totW w - massW w G) * (totW w - massW w G) := by
  rw [massW_darwinW w G (fun x => !G x)]
  have h1 : massW w (fun x => !G x && G x) = 0 :=
    massW_zero_of_false w (fun x => by cases G x <;> simp)
  have h2 : massW w (fun x => !G x && !G x) = massW w (fun x => !G x) :=
    massW_congr w (fun x => by cases G x <;> simp)
  have h3 : massW w (fun x => !G x) = totW w - massW w G := by
    have hc := massW_compl w G
    omega
  rw [h1, h2, h3]
  simp

/-- Aritmética de la ronda, forma paramétrica: `(2(a+b)−a)a + b² = (a+b)²`. -/
theorem darwin_arith2 (a b : Nat) :
    (2 * (a + b) - a) * a + b * b = (a + b) * (a + b) := by
  have e1 : 2 * (a + b) - a = a + 2 * b := by omega
  have h2 : (a + b) * (a + b) = (a * a + b * a) + (a * b + b * b) := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  rw [e1, h2, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b a]
  omega

/-- Aritmética de la ronda: `(2T−a)a + (T−a)² = T²`. -/
theorem darwin_arith (T a : Nat) (h : a ≤ T) :
    (2 * T - a) * a + (T - a) * (T - a) = T * T := by
  obtain ⟨b, hb⟩ : ∃ b, T = a + b := ⟨T - a, by omega⟩
  rw [hb]
  have hba : a + b - a = b := by omega
  rw [hba]
  exact darwin_arith2 a b

/-- La ronda conserva la masa total: `(2T−a)a + (T−a)² = T²`. -/
theorem totW_darwinW {n : Nat} (w : Assignment n → Nat) (G : Assignment n → Bool) :
    totW (darwinW w G) = totW w * totW w := by
  have h := massW_darwinW w G (fun _ => true)
  rw [massW_true] at h
  have h1 : massW w (fun x => true && G x) = massW w G :=
    massW_congr w (fun x => by cases G x <;> simp)
  have h2 : massW w (fun x => true && !G x) = totW w - massW w G := by
    have hc := massW_compl w G
    have he : massW w (fun x => true && !G x) = massW w (fun x => !G x) :=
      massW_congr w (fun x => by cases G x <;> simp)
    omega
  rw [h1, h2] at h
  rw [h]
  exact darwin_arith (totW w) (massW w G) (massW_le_totW w G)

/-- Rondas encadenadas: `t` rondas darwinianas sucesivas. -/
def darwinIter {n : Nat} (w : Assignment n → Nat) (G : Assignment n → Bool) :
    Nat → Assignment n → Nat
  | 0 => w
  | t + 1 => darwinW (darwinIter w G t) G

/-- La masa total tras `t` rondas es `T^{2^t}`. -/
theorem totW_darwinIter {n : Nat} (w : Assignment n → Nat) (G : Assignment n → Bool) :
    (t : Nat) → totW (darwinIter w G t) = totW w ^ (2 ^ t)
  | 0 => by simp [darwinIter]
  | t + 1 => by
    show totW (darwinW (darwinIter w G t) G) = totW w ^ (2 ^ (t + 1))
    rw [totW_darwinW, totW_darwinIter w G t]
    have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.two_mul]
    rw [h2, Nat.pow_add]

/-- `lem:darwin-invariante` (iii), fracaso: tras `t` rondas la masa de `¬G` es
`(T − a)^{2^t}`, es decir la probabilidad de fallar `(1−p)^{2^t}`. -/
theorem massW_darwinIter_fail {n : Nat} (w : Assignment n → Nat) (G : Assignment n → Bool) :
    (t : Nat) → massW (darwinIter w G t) (fun x => !G x)
      = (totW w - massW w G) ^ (2 ^ t)
  | 0 => by
    show massW w (fun x => !G x) = (totW w - massW w G) ^ (2 ^ 0)
    have hc := massW_compl w G
    simp
    omega
  | t + 1 => by
    show massW (darwinW (darwinIter w G t) G) (fun x => !G x)
      = (totW w - massW w G) ^ (2 ^ (t + 1))
    rw [massW_darwinW_fail]
    have hb : totW (darwinIter w G t) - massW (darwinIter w G t) G
        = (totW w - massW w G) ^ (2 ^ t) := by
      have hc := massW_compl (darwinIter w G t) G
      have hf := massW_darwinIter_fail w G t
      omega
    rw [hb]
    have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.two_mul]
    rw [h2, Nat.pow_add]

/-- `lem:darwin-invariante` (iii), éxito: `p_t = 1 − (1−p)^{2^t}` en recuentos,
`a_t + (T − a)^{2^t} = T^{2^t}`. -/
theorem massW_darwinIter_G {n : Nat} (w : Assignment n → Nat) (G : Assignment n → Bool) :
    (t : Nat) → massW (darwinIter w G t) G + (totW w - massW w G) ^ (2 ^ t)
      = totW w ^ (2 ^ t) := by
  intro t
  have hc := massW_compl (darwinIter w G t) G
  rw [massW_darwinIter_fail, totW_darwinIter] at hc
  exact hc

/-- `lem:darwin-invariante` (iii), invariancia condicionada: tras `t` rondas,
`Pr_t[A | G] = Pr_0[A | G]` en forma entera. -/
theorem massW_darwinIter_cond {n : Nat} (w : Assignment n → Nat) (G A : Assignment n → Bool) :
    (t : Nat) → massW (darwinIter w G t) (fun x => A x && G x) * massW w G
      = massW w (fun x => A x && G x) * massW (darwinIter w G t) G
  | 0 => rfl
  | t + 1 => by
    show massW (darwinW (darwinIter w G t) G) (fun x => A x && G x) * massW w G
      = massW w (fun x => A x && G x) * massW (darwinW (darwinIter w G t) G) G
    rw [massW_darwinW_cond, massW_darwinW_G]
    have ih := massW_darwinIter_cond w G A t
    rw [Nat.mul_assoc, ih, ← Nat.mul_assoc,
      Nat.mul_comm (2 * totW (darwinIter w G t) - massW (darwinIter w G t) G), Nat.mul_assoc]


/-! ## 8. Contracción exacta: el mapa de hermanos baja un nivel -/

/-- Congruencia del recuento. -/
theorem countP_congr' {α : Type} (p q : α → Bool) :
    (l : List α) → (∀ x ∈ l, p x = q x) → l.countP p = l.countP q
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.countP_cons, List.countP_cons, h x (by simp),
      countP_congr' p q xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Paso de nivel (`thm:contraccion-exacta`): de `b` sobre `k+1` bits se
obtiene `b'` sobre `k` bits aplicando el cuantificador `Q` a las dos ramas. -/
def evalStep {k : Nat} (Q : Bool → Bool → Bool) (b : Assignment (k + 1) → Bool) :
    Assignment k → Bool :=
  fun v => Q (b (consAssign true v)) (b (consAssign false v))

/-- `thm:contraccion-exacta` (iii): en una pareja de hermanos el bit de salida
depende sólo de la cola común, y vale `evalStep Q b (tail u₁)` si `Q` es
simétrica. -/
theorem sib_bit_eq {k : Nat} (Q : Bool → Bool → Bool) (hQ : ∀ x y, Q x y = Q y x)
    (b : Assignment (k + 1) → Bool) {u1 u2 : Assignment (k + 1)}
    (h : sib u1 u2 = true) :
    Q (b u1) (b u2) = evalStep Q b (tail u1) := by
  simp only [sib, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpos, hhead⟩ := h
  have htail : tail u2 = tail u1 := (pos_inj k _ _ hpos).symm
  have h1 : u1 = consAssign (head u1) (tail u1) := (consAssign_head_tail u1).symm
  have h2 : u2 = consAssign (head u2) (tail u2) := (consAssign_head_tail u2).symm
  cases hh : head u1 <;> cases hh2 : head u2
  · exact absurd (hh.trans hh2.symm) hhead
  · rw [h1, h2, hh, hh2, htail]
    exact hQ _ _
  · rw [h1, h2, hh, hh2, htail]
    rfl
  · exact absurd (hh.trans hh2.symm) hhead

/-- `thm:contraccion-exacta` (iii): todas las parejas de hermanos caen en la
gráfica de `evalStep Q b`, es decir el número de parejas de hermanos cuyo bit
de salida coincide con el de su cola es el total `2^{k+1}`. -/
theorem countP_sib_phi {k : Nat} (Q : Bool → Bool → Bool) (hQ : ∀ x y, Q x y = Q y x)
    (b : Assignment (k + 1) → Bool) :
    (allPairs k).countP (fun p => sib p.1 p.2
      && decide (Q (b p.1) (b p.2) = evalStep Q b (tail p.1))) = 2 ^ (k + 1) := by
  rw [← countP_sib_total k]
  apply countP_congr'
  intro p _
  cases h : sib p.1 p.2
  · simp
  · simp [sib_bit_eq Q hQ b h]

/-- `thm:contraccion-exacta` (iii): condicionada a los hermanos, la ley imagen
es uniforme sobre la gráfica de `evalStep Q b` (dos parejas por cola `v`, y el
bit es el correcto). -/
theorem countP_sib_phi_tail {k : Nat} (Q : Bool → Bool → Bool) (hQ : ∀ x y, Q x y = Q y x)
    (b : Assignment (k + 1) → Bool) (v : Assignment k) :
    (allPairs k).countP (fun p => sib p.1 p.2 && decide (pos (tail p.1) = pos v)
      && decide (Q (b p.1) (b p.2) = evalStep Q b v)) = 2 := by
  rw [← countP_sib_tail k v]
  apply countP_congr'
  intro p _
  cases h : sib p.1 p.2
  · simp
  · cases hp : decide (pos (tail p.1) = pos v)
    · simp
    · have hbit := sib_bit_eq Q hQ b h
      have hv : tail p.1 = v := pos_inj k _ _ (of_decide_eq_true hp)
      rw [hv] at hbit
      simp [hbit]


/-! ## 9. LOGOS exacto: iteración de niveles y semántica de los cuantificadores -/

/-- La única asignación de cero variables. -/
def emp : Assignment 0 := fun i => i.elim0

/-- Un paso de nivel para `∀`: "todos los hijos de cada cola" es "todos los
nodos". -/
theorem evalStep_and_iff {m : Nat} (f : Assignment (m + 1) → Bool) :
    (∀ v : Assignment m, evalStep (fun a b => a && b) f v = true)
      ↔ (∀ u : Assignment (m + 1), f u = true) := by
  constructor
  · intro H u
    have hu : consAssign (head u) (tail u) = u := consAssign_head_tail u
    have step : (f (consAssign true (tail u)) && f (consAssign false (tail u))) = true :=
      H (tail u)
    have hs := step
    simp only [Bool.and_eq_true] at hs
    cases hh : head u
    · rw [← hu, hh]; exact hs.2
    · rw [← hu, hh]; exact hs.1
  · intro H v
    show (f (consAssign true v) && f (consAssign false v)) = true
    rw [H (consAssign true v), H (consAssign false v)]
    rfl

/-- Un paso de nivel para `∃`: "hay un hijo que cumple" es "hay un nodo que
cumple". -/
theorem evalStep_or_iff {m : Nat} (f : Assignment (m + 1) → Bool) :
    (∃ v : Assignment m, evalStep (fun a b => a || b) f v = true)
      ↔ (∃ u : Assignment (m + 1), f u = true) := by
  constructor
  · rintro ⟨v, hv⟩
    have hv' := hv
    simp only [evalStep, Bool.or_eq_true] at hv'
    rcases hv' with h | h
    · exact ⟨consAssign true v, h⟩
    · exact ⟨consAssign false v, h⟩
  · rintro ⟨u, hu⟩
    refine ⟨tail u, ?_⟩
    show (f (consAssign true (tail u)) || f (consAssign false (tail u))) = true
    have hu' : consAssign (head u) (tail u) = u := consAssign_head_tail u
    cases hh : head u
    · rw [hh] at hu'
      rw [hu', hu]
      simp
    · rw [hh] at hu'
      rw [hu', hu]
      simp

/-- Iteración de `evalStep`: `t` niveles bajados. -/
def stepIter (Q : Bool → Bool → Bool) : (t : Nat) → (Assignment t → Bool) → (Assignment 0 → Bool)
  | 0, f => f
  | t + 1, f => stepIter Q t (evalStep Q f)

/-- LOGOS con sólo `∀` (`thm:logos-exacto`, caso universal): tras `t` pasos de
nivel el bit es el valor de verdad de la fórmula universalmente cuantificada. -/
theorem stepIter_and (t : Nat) (f : Assignment t → Bool) :
    stepIter (fun a b => a && b) t f emp = true ↔ (∀ u : Assignment t, f u = true) := by
  induction t with
  | zero =>
    constructor
    · intro h u
      have hu : u = emp := by funext i; exact i.elim0
      rw [hu]; exact h
    · intro h; exact h emp
  | succ t ih =>
    exact (ih (evalStep (fun a b => a && b) f)).trans (evalStep_and_iff f)

/-- LOGOS con sólo `∃` (`thm:logos-exacto`, caso existencial): tras `t` pasos
de nivel el bit es el valor de verdad de la fórmula existencialmente
cuantificada. -/
theorem stepIter_or (t : Nat) (f : Assignment t → Bool) :
    stepIter (fun a b => a || b) t f emp = true ↔ (∃ u : Assignment t, f u = true) := by
  induction t with
  | zero =>
    constructor
    · intro h
      exact ⟨emp, h⟩
    · rintro ⟨u, hu⟩
      have hu' : u = emp := by funext i; exact i.elim0
      rw [hu'] at hu; exact hu
  | succ t ih =>
    exact (ih (evalStep (fun a b => a || b) f)).trans (evalStep_or_iff f)

/-! ## 10. LOGOS con cadena arbitraria de cuantificadores (alternantes) -/

/-- Tipo de cuantificador: universal o existencial. -/
inductive QT : Type where
  | all : QT
  | ex : QT

/-- Operador booleano asociado a cada cuantificador. -/
def QT.op : QT → Bool → Bool → Bool
  | .all => fun a b => a && b
  | .ex => fun a b => a || b

/-- Semántica de un cuantificador sobre una familia de proposiciones. -/
def semOne : QT → (Bool → Prop) → Prop
  | .all, P => ∀ b, P b
  | .ex, P => ∃ b, P b

/-- Un paso de cuantificador sobre una función booleana de palabras: la palabra
crece por el final. -/
def redQ (q : QT) (f : List Bool → Bool) : List Bool → Bool :=
  fun w => q.op (f (w ++ [true])) (f (w ++ [false]))

/-- Evaluación operativa: se aplican los cuantificadores de la lista. -/
def runF : List QT → (List Bool → Bool) → (List Bool → Bool)
  | [], f => f
  | q :: qs, f => runF qs (redQ q f)

/-- El bit final de una cadena de cuantificadores aplicada a la palabra vacía. -/
def runQ (qs : List QT) (f : List Bool → Bool) : Bool := runF qs f []

/-- Semántica estándar: `Q₁x₁ … Q_mx_m φ` con `x₁` la primera letra. -/
def semQ : List QT → (List Bool → Bool) → Prop
  | [], f => f [] = true
  | q :: qs, f => semOne q (fun b => semQ qs (fun v => f (b :: v)))

/-- Un paso booleano es un cuantificador: si `A` decide `P true` y `B` decide
`P false`, entonces `q.op A B = true` es `semOne q P`. -/
theorem op_true_iff (q : QT) {A B : Bool} {P : Bool → Prop}
    (h1 : A = true ↔ P true) (h2 : B = true ↔ P false) :
    (q.op A B = true) ↔ semOne q P := by
  cases q with
  | all =>
    simp only [QT.op, semOne, Bool.and_eq_true]
    constructor
    · rintro ⟨ha, hb⟩ b
      cases b
      · exact h2.mp hb
      · exact h1.mp ha
    · intro h
      exact ⟨h1.mpr (h true), h2.mpr (h false)⟩
  | ex =>
    simp only [QT.op, semOne, Bool.or_eq_true]
    constructor
    · rintro (ha | hb)
      · exact ⟨true, h1.mp ha⟩
      · exact ⟨false, h2.mp hb⟩
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inr (h2.mpr hb)
      · exact Or.inl (h1.mpr hb)

/-- `runF` sobre una concatenación. -/
theorem runF_append (rs ts : List QT) :
    (f : List Bool → Bool) → runF (rs ++ ts) f = runF ts (runF rs f) := by
  induction rs with
  | nil => intro f; rfl
  | cons q rs ih =>
    intro f
    show runF (rs ++ ts) (redQ q f) = runF ts (runF rs (redQ q f))
    exact ih (redQ q f)

/-- Invariancia operativa: con prefijo `w` acumulado, la evaluación operativa
decide la semántica estándar de la cadena. -/
theorem runF_reverse_sem (qs : List QT) :
    (f : List Bool → Bool) → (w : List Bool) →
    (runF qs.reverse f w = true) ↔ semQ qs (fun v => f (w ++ v)) := by
  induction qs with
  | nil =>
    intro f w
    show (f w = true) ↔ (f (w ++ []) = true)
    rw [List.append_nil]
  | cons q qs ih =>
    intro f w
    rw [List.reverse_cons]
    show (runF (qs.reverse ++ [q]) f w = true) ↔ semQ (q :: qs) (fun v => f (w ++ v))
    rw [runF_append]
    show (redQ q (runF qs.reverse f) w = true) ↔ _
    show (q.op (runF qs.reverse f (w ++ [true])) (runF qs.reverse f (w ++ [false])) = true)
      ↔ semOne q (fun b => semQ qs (fun v => f (w ++ (b :: v))))
    apply op_true_iff
    · rw [ih f (w ++ [true])]
      have h : (fun v => f ((w ++ [true]) ++ v)) = (fun v => f (w ++ (true :: v))) := by
        funext v
        rw [List.append_assoc, List.cons_append, List.nil_append]
      rw [h]
    · rw [ih f (w ++ [false])]
      have h : (fun v => f ((w ++ [false]) ++ v)) = (fun v => f (w ++ (false :: v))) := by
        funext v
        rw [List.append_assoc, List.cons_append, List.nil_append]
      rw [h]

/-- **LOGOS exacto con cuantificadores alternantes**: la evaluación operativa
(`&&` para `∀`, `||` para `∃`) decide exactamente la fórmula cuantificada. -/
theorem runQ_sem (qs : List QT) (f : List Bool → Bool) :
    runQ qs.reverse f = true ↔ semQ qs f := by
  show runF qs.reverse f [] = true ↔ semQ qs f
  have h := runF_reverse_sem qs f []
  rw [h]
  have e : (fun v => f ([] ++ v)) = f := by
    funext v
    rw [List.nil_append]
  rw [e]

/-- Semántica de `m` cuantificadores universales. -/
theorem semQ_all : (m : Nat) → (f : List Bool → Bool) →
    (semQ (List.replicate m QT.all) f ↔ ∀ v : List Bool, v.length = m → f v = true)
  | 0, f => by
    show (f [] = true) ↔ (∀ v : List Bool, v.length = 0 → f v = true)
    constructor
    · intro h v hv
      cases v with
      | nil => exact h
      | cons a as => simp at hv
    · intro h
      exact h [] rfl
  | m + 1, f => by
    show semOne QT.all (fun b => semQ (List.replicate m QT.all) (fun v => f (b :: v))) ↔ _
    have hstep : semOne QT.all (fun b => semQ (List.replicate m QT.all) (fun v => f (b :: v)))
        ↔ (∀ b : Bool, ∀ v : List Bool, v.length = m → f (b :: v) = true) := by
      constructor
      · intro h b v hv
        exact (semQ_all m (fun v => f (b :: v))).mp (h b) v hv
      · intro h b
        exact (semQ_all m (fun v => f (b :: v))).mpr (h b)
    rw [hstep]
    constructor
    · intro h v hv
      cases v with
      | nil => simp at hv
      | cons a as =>
        apply h a as
        simp at hv
        omega
    · intro h b v hv
      apply h (b :: v)
      simp only [List.length_cons]
      omega

/-- **LOGOS universal exacto**: `m` cuantificadores universales con `&&` dan la
verdad universal sobre `{true,false}^m`. -/
theorem runQ_all (m : Nat) (f : List Bool → Bool) :
    runQ (List.replicate m QT.all).reverse f = true
      ↔ (∀ v : List Bool, v.length = m → f v = true) := by
  rw [runQ_sem, semQ_all]

/-! ## 11. Negabinario: valor de una palabra, Horner, P − N y unicidad -/

/-- Bit como entero. -/
def bitInt (b : Bool) : Int := if b then 1 else 0

/-- Valor negabinario de una palabra (bit menos significativo primero):
`wval (x₀, …, x_{W−1}) = Σ_k x_k (−2)^k`. -/
def wval : List Bool → Int
  | [] => 0
  | b :: bs => bitInt b + (-2) * wval bs

theorem wval_nil : wval [] = 0 := rfl

theorem wval_cons (b : Bool) (bs : List Bool) :
    wval (b :: bs) = bitInt b + (-2) * wval bs := rfl

/-- Horner (documento, «Evaluación de Horner»): recorrer los bits con
`ACC ← ACC·(−2) + bit` desde el más significativo da el valor. -/
theorem wval_horner (xs : List Bool) :
    xs.reverse.foldl (fun acc b => acc * (-2) + bitInt b) 0 = wval xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      rw [List.reverse_cons, List.foldl_append]
      show (bs.reverse.foldl (fun acc b => acc * (-2) + bitInt b) 0) * (-2) + bitInt b
        = wval (b :: bs)
      rw [ih, wval_cons, Int.mul_comm (wval bs) (-2), Int.add_comm]

/-- El valor de una concatenación: `wval (xs ++ ys) = wval xs + (−2)^{|xs|}·wval ys`. -/
theorem wval_append (xs ys : List Bool) :
    wval (xs ++ ys) = wval xs + (-2) ^ xs.length * wval ys := by
  induction xs with
  | nil =>
      show wval ys = wval [] + (-2) ^ ([] : List Bool).length * wval ys
      simp [wval]
  | cons b bs ih =>
      rw [List.cons_append, wval_cons, wval_cons, ih, List.length_cons, Int.pow_succ,
        Int.mul_add, ← Int.mul_assoc, Int.mul_comm (-2 : Int) ((-2) ^ bs.length)]
      omega

/-- Reparto en potencias pares e impares: `P` y `N` del documento. -/
def pnPair : List Bool → Int × Int
  | [] => (0, 0)
  | b :: bs => (bitInt b + 2 * (pnPair bs).2, 2 * (pnPair bs).1)

/-- `P`: suma de `2^k` con `x_k = 1` y `k` par. -/
def posPart (xs : List Bool) : Int := (pnPair xs).1

/-- `N`: suma de `2^k` con `x_k = 1` y `k` impar. -/
def negPart (xs : List Bool) : Int := (pnPair xs).2

/-- `Σ_k x_k (−2)^k = P − N` (documento, «Conversión entre negabinario y entero
escalado»). -/
theorem wval_eq_pn (xs : List Bool) : wval xs = posPart xs - negPart xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      rw [wval_cons, ih]
      simp only [posPart, negPart, pnPair]
      omega

/-- `2^n > 0` en `Int`. -/
theorem two_pow_pos : (n : Nat) → (0 : Int) < (2 : Int) ^ n
  | 0 => by decide
  | n + 1 => by
      rw [Int.pow_succ]
      have ih := two_pow_pos n
      omega

/-- Cota de suma de potencias: `|wval xs| < 2^{|xs|}`. -/
theorem wval_bounds (xs : List Bool) :
    -((2 : Int) ^ xs.length) < wval xs ∧ wval xs < (2 : Int) ^ xs.length := by
  induction xs with
  | nil =>
      show -((2 : Int) ^ ([] : List Bool).length) < 0
        ∧ (0 : Int) < (2 : Int) ^ ([] : List Bool).length
      decide
  | cons b bs ih =>
      rw [wval_cons, List.length_cons, Int.pow_succ]
      obtain ⟨hlo, hhi⟩ := ih
      have h2 : (1 : Int) ≤ (2 : Int) ^ bs.length := by
        have := two_pow_pos bs.length
        omega
      cases b <;> simp only [bitInt] <;> constructor <;> omega

/-- Unicidad de la representación (documento, «Recíprocamente»): dos palabras
de la misma longitud con el mismo valor son iguales. -/
theorem wval_inj : (xs ys : List Bool) → wval xs = wval ys → xs.length = ys.length →
    xs = ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys _ hlen
      cases ys with
      | nil => rfl
      | cons c cs => simp at hlen
  | cons b bs ih =>
      intro ys h hlen
      cases ys with
      | nil => simp at hlen
      | cons c cs =>
          simp only [List.length_cons] at hlen
          have hl : bs.length = cs.length := by omega
          have h' : bitInt b + (-2) * wval bs = bitInt c + (-2) * wval cs := h
          cases b <;> cases c
          · have hw : wval bs = wval cs := by simp [bitInt] at h'; omega
            rw [ih cs hw hl]
          · exfalso; simp [bitInt] at h'; omega
          · exfalso; simp [bitInt] at h'; omega
          · have hw : wval bs = wval cs := by simp [bitInt] at h'; omega
            rw [ih cs hw hl]

/-- Recurrencia negabinaria (documento, «Conversión entre negabinario y entero
escalado»): si `N k = x_k − 2·N(k+1)`, entonces
`N 0 = Σ_k x_k (−2)^k + (−2)^W · N W`. -/
theorem wval_recur (xs : List Bool) :
    (N : Nat → Int) →
    (∀ k, k < xs.length → N k = bitInt (xs.getD k false) + (-2) * N (k + 1)) →
    N 0 = wval xs + (-2) ^ xs.length * N xs.length := by
  induction xs with
  | nil =>
      intro N _
      show N 0 = wval [] + (-2) ^ ([] : List Bool).length * N ([] : List Bool).length
      simp [wval]
  | cons b bs ih =>
      intro N h
      have h0 : N 0 = bitInt b + (-2) * N 1 := by
        have hh := h 0 (by simp)
        simpa using hh
      have htail : ∀ k, k < bs.length →
          (fun j => N (j + 1)) k
            = bitInt (bs.getD k false) + (-2) * (fun j => N (j + 1)) (k + 1) := by
        intro k hk
        have hh := h (k + 1) (by simp; omega)
        simpa using hh
      have hih := ih (fun j => N (j + 1)) htail
      rw [h0, hih, wval_cons, List.length_cons, Int.pow_succ,
        Int.mul_add, ← Int.mul_assoc, Int.mul_comm (-2 : Int) ((-2) ^ bs.length)]
      omega

end Riveros.Clonic
