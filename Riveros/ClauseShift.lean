import Riveros.Wf

/-!
# P14.4 (etapa 4b-5, parte 1) — Literales acotados y CNF desplazada por fila

La etapa 4b-5 debe construir la CNF del tableau: `T+1` filas de `cfgLen L D` bits, cada una
desplazada `j * cfgLen L D` posiciones. El obstáculo inmediato es doble:

1. **La cota de literales**: todas las cláusulas de `formClauses L D` miran bits
   `< cfgLen L D` (`CnfLitsLt`, **`formClauses_litsLt`**). Sin eso no se puede *desplazar*
   una familia de cláusulas de una fila a la siguiente.
2. **El desplazamiento**: `shiftCnf δ cs` suma `δ` a cada índice de literal, y su
   satisfacción es la de la familia original leída con ese desplazamiento
   (`cnfSatAt`, **`cnfSat_shiftCnf`**). Cuando la CNF es de literales acotados por `k`, leer
   con desplazamiento `off` es leer la **ventana** `readBits k off v`
   (**`cnfSatAt_eq_cnfSat_readBits`**).

Con eso, la CNF de las filas `j < T + 1` es `rowsCnf L D T` y **`cnfSat_rowsCnf`** dice que se
satisface exactamente cuando cada ventana `rowAt L D j` es una fila válida.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Fuente: P14.4 etapa 4b-5
(plan `docs/PLAN_PRUEBAS_LEAN.md`).
-/

namespace Riveros.Cx

/-! ## 1. La cota de literales -/

/-- Todos los literales de una CNF tienen índice por debajo de `n`. -/
def CnfLitsLt (n : Nat) (cs : Cnf) : Prop := ∀ C, C ∈ cs → ∀ l, l ∈ C → l.1 < n

theorem CnfLitsLt_mono {n m : Nat} {cs : Cnf} (h : CnfLitsLt n cs) (hnm : n ≤ m) :
    CnfLitsLt m cs := fun C hC l hl => Nat.lt_of_lt_of_le (h C hC l hl) hnm

/-- Cota de las cláusulas de unario: `off + m`. -/
theorem prefClauses_litsLt (m off : Nat) : CnfLitsLt (off + m) (prefClauses m off) := by
  intro C hC l hl
  unfold prefClauses at hC
  rcases List.mem_map.mp hC with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> omega

/-- Cota de las cláusulas de tope: `off + m` (para `m ≥ 1`). -/
theorem topClauses_litsLt {m : Nat} (hm : 1 ≤ m) (off : Nat) :
    CnfLitsLt (off + m) (topClauses m off) := by
  intro C hC l hl
  unfold topClauses at hC
  simp only [List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hl
  subst hl
  omega

/-- Cota de las cláusulas de relleno: `off + (L+1) + L`. -/
theorem padClauses_litsLt (L off : Nat) :
    CnfLitsLt (off + (L + 1) + L) (padClauses L off) := by
  intro C hC l hl
  unfold padClauses at hC
  rcases List.mem_map.mp hC with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> omega

/-- Cota de las cláusulas de pila. -/
theorem tailClauses_litsLt (D L : Nat) :
    CnfLitsLt (oCs L D + D * (L + 1)) (tailClauses D L) := by
  intro C hC l hl
  unfold tailClauses at hC
  rcases List.mem_map.mp hC with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  have hoff := offsets_lt L D
  have hmul : j * (L + 1) < D * (L + 1) :=
    Nat.mul_lt_mul_of_pos_right hj (by omega)
  have hjD : j < D * (L + 1) := by
    have h1 : D * 1 ≤ D * (L + 1) := Nat.mul_le_mul_left D (by omega)
    omega
  rcases hl with rfl | rfl
  · omega
  · unfold cellOff; omega

/-- **La cota que faltaba**: todas las cláusulas de `formClauses L D` miran bits
`< cfgLen L D`. -/
theorem formClauses_litsLt (L D : Nat) : CnfLitsLt (cfgLen L D) (formClauses L D) := by
  have hoff := offsets_lt L D
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  intro C hC l hl
  rw [formClauses] at hC
  rcases List.mem_flatten.mp hC with ⟨piece, hp, hCp⟩
  simp only [formPieces, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CnfLitsLt_mono (prefClauses_litsLt (L + 1) (oPc L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (topClauses_litsLt (by omega) (oPc L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (prefClauses_litsLt (D + 1) (oCsN L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (topClauses_litsLt (by omega) (oCsN L D)) (by omega) C hCp l hl
  · -- las `D` celdas de la pila
    rcases List.mem_flatMap.mp hCp with ⟨j, hj, hCj⟩
    rw [List.mem_range] at hj
    have hmul : j * (L + 1) < D * (L + 1) := Nat.mul_lt_mul_of_pos_right hj (by omega)
    rcases List.mem_append.mp hCj with h1 | h1
    · exact CnfLitsLt_mono (prefClauses_litsLt (L + 1) (cellOff L D j))
        (by unfold cellOff; omega) C h1 l hl
    · exact CnfLitsLt_mono (topClauses_litsLt (by omega) (cellOff L D j))
        (by unfold cellOff; omega) C h1 l hl
  · exact CnfLitsLt_mono (prefClauses_litsLt (L + 1) (oRd L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (topClauses_litsLt (by omega) (oRd L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (prefClauses_litsLt (L + 1) (oWrd L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (topClauses_litsLt (by omega) (oWrd L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (prefClauses_litsLt (L + 1) (oInp L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (topClauses_litsLt (by omega) (oInp L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (padClauses_litsLt L (oInp L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (prefClauses_litsLt (L + 1) (oWit L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (topClauses_litsLt (by omega) (oWit L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (padClauses_litsLt L (oWit L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (prefClauses_litsLt (L + 1) (oAux L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (topClauses_litsLt (by omega) (oAux L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (padClauses_litsLt L (oAux L D)) (by omega) C hCp l hl
  · exact CnfLitsLt_mono (tailClauses_litsLt D L) (by omega) C hCp l hl

/-! ## 2. El desplazamiento de una familia de cláusulas -/

/-- Suma `δ` a todos los índices de literal de una cláusula. -/
def shiftCl (δ : Nat) (C : Cl) : Cl := C.map (fun l => (l.1 + δ, l.2))

/-- Suma `δ` a todos los índices de literal de una CNF. -/
def shiftCnf (δ : Nat) (cs : Cnf) : Cnf := cs.map (shiftCl δ)

theorem CnfLitsLt_shiftCl {n δ : Nat} {C : Cl} (h : ∀ l ∈ C, l.1 < n) :
    ∀ l ∈ shiftCl δ C, l.1 < n + δ := by
  intro l hl
  unfold shiftCl at hl
  rcases List.mem_map.mp hl with ⟨l', hl', rfl⟩
  have := h l' hl'
  omega

theorem CnfLitsLt_shiftCnf {n δ : Nat} {cs : Cnf} (h : CnfLitsLt n cs) :
    CnfLitsLt (n + δ) (shiftCnf δ cs) := by
  intro C hC l hl
  unfold shiftCnf at hC
  rcases List.mem_map.mp hC with ⟨C', hC', rfl⟩
  exact CnfLitsLt_shiftCl (h C' hC') l hl

/-- Satisfacción de una cláusula **leída con desplazamiento**. -/
def clTrueAt (off : Nat) (C : Cl) (v : Word) : Bool :=
  C.any (fun l => (v.getD (off + l.1) false == l.2))

/-- Satisfacción de una CNF leída con desplazamiento. -/
def cnfSatAt (off : Nat) (cs : Cnf) (v : Word) : Bool :=
  cs.all (fun C => clTrueAt off C v)

theorem litHolds_shiftCl {δ i : Nat} {b : Bool} {v : Word} :
    (v.getD (i + δ) false == b) = (v.getD (δ + i) false == b) := by
  rw [Nat.add_comm i δ]

theorem clTrue_shiftCl (δ : Nat) (C : Cl) (v : Word) :
    clTrue (shiftCl δ C) v = clTrueAt δ C v := by
  unfold clTrue shiftCl clTrueAt
  induction C with
  | nil => rfl
  | cons l ls ih =>
      have h1 : litHolds (l.1 + δ, l.2) v = (v.getD (δ + l.1) false == l.2) := by
        unfold litHolds; exact litHolds_shiftCl
      show (litHolds (l.1 + δ, l.2) v || List.any (ls.map (fun l => (l.1 + δ, l.2))) (fun l => litHolds l v))
        = ((v.getD (δ + l.1) false == l.2) || List.any ls (fun l => (v.getD (δ + l.1) false == l.2)))
      rw [h1]
      exact congrArg (fun b => ((v.getD (δ + l.1) false == l.2) || b)) ih

/-- **Satisfacción de la CNF desplazada**: es la CNF original leída con desplazamiento. -/
theorem cnfSat_shiftCnf (δ : Nat) (cs : Cnf) (v : Word) :
    cnfSat (shiftCnf δ cs) v = cnfSatAt δ cs v := by
  induction cs with
  | nil => rfl
  | cons C rest ih =>
      show (clTrue (shiftCl δ C) v
          && List.all (rest.map (shiftCl δ)) (fun C'' => clTrue C'' v))
        = (clTrueAt δ C v && List.all rest (fun C'' => clTrueAt δ C'' v))
      rw [clTrue_shiftCl]
      exact congrArg (fun b => (clTrueAt δ C v && b)) ih

/-! ## 3. Leer con desplazamiento es leer la ventana -/

/-- Una cláusula de literales acotados por `k` se lee igual con desplazamiento que sobre la
ventana `readBits k off v`. -/
theorem clTrueAt_eq_readBits {k : Nat} {C : Cl} (hC : ∀ l ∈ C, l.1 < k)
    (off : Nat) (v : Word) :
    clTrueAt off C v = clTrue C (readBits k off v) := by
  unfold clTrueAt clTrue
  induction C with
  | nil => rfl
  | cons l ls ih =>
      have hl : l.1 < k := hC l (by simp)
      have hls : ∀ l' ∈ ls, l'.1 < k := fun l' hl' => hC l' (by simp [hl'])
      have h1 : (v.getD (off + l.1) false == l.2)
          = ((readBits k off v).getD l.1 false == l.2) := by
        rw [readBits_getD_lt k off l.1 v hl]
      show ((v.getD (off + l.1) false == l.2)
          || List.any ls (fun l' => (v.getD (off + l'.1) false == l'.2)))
        = (((readBits k off v).getD l.1 false == l.2)
          || List.any ls (fun l' => ((readBits k off v).getD l'.1 false == l'.2)))
      rw [h1]
      exact congrArg (fun b => (((readBits k off v).getD l.1 false == l.2) || b)) (ih hls)

/-- **Leer con desplazamiento es leer la ventana** `readBits k off v`. -/
theorem cnfSatAt_eq_cnfSat_readBits {k : Nat} {cs : Cnf} (h : CnfLitsLt k cs)
    (off : Nat) (v : Word) :
    cnfSatAt off cs v = cnfSat cs (readBits k off v) := by
  unfold cnfSatAt cnfSat
  induction cs with
  | nil => rfl
  | cons C rest ih =>
      have hC : ∀ l ∈ C, l.1 < k := h C (by simp)
      have hrest : CnfLitsLt k rest := fun C' hC' => h C' (by simp [hC'])
      show (clTrueAt off C v && _) = (clTrue C (readBits k off v) && _)
      rw [clTrueAt_eq_readBits hC off v, ih hrest]

/-! ## 4. La CNF de las filas -/

/-- La ventana de la fila `j`: los `cfgLen L D` bits a partir de `j * cfgLen L D`. -/
def rowAt (L D j : Nat) (v : Word) : Word :=
  readBits (cfgLen L D) (j * cfgLen L D) v

theorem rowAt_length (L D j : Nat) (v : Word) : (rowAt L D j v).length = cfgLen L D :=
  readBits_length' _ _ _

/-- **`cnfSatAt` de la forma de fila es la forma de la ventana**. -/
theorem cnfSatAt_formClauses (L D off : Nat) (v : Word) :
    cnfSatAt off (formClauses L D) v = cnfSat (formClauses L D) (readBits (cfgLen L D) off v) :=
  cnfSatAt_eq_cnfSat_readBits (formClauses_litsLt L D) off v

/-- `cnfSatAt` de la forma de fila equivale a que la ventana sea una fila válida. -/
theorem cnfSatAt_formClauses_iff (L D off : Nat) (v : Word) :
    cnfSatAt off (formClauses L D) v = true
      ↔ rowOK L D (readBits (cfgLen L D) off v) = true := by
  rw [cnfSatAt_formClauses]
  unfold rowOK
  rw [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; exact ⟨readBits_length' _ _ _, h⟩
  · intro h; exact h.2

/-- **La CNF de las `T + 1` filas**: cada familia de cláusulas estructurales desplazada a su
fila. -/
def rowsCnf (L D T : Nat) : Cnf :=
  (List.range (T + 1)).flatMap (fun j => shiftCnf (j * cfgLen L D) (formClauses L D))

/-- **Satisfacción de la CNF de las filas**: se satisface exactamente cuando **cada**
ventana `rowAt L D j` es una fila válida. -/
theorem cnfSat_rowsCnf {L D T : Nat} {v : Word} :
    cnfSat (rowsCnf L D T) v = true
      ↔ ∀ j, j < T + 1 → rowOK L D (rowAt L D j v) = true := by
  unfold rowsCnf
  rw [cnfSat_flatMap, List.all_eq_true]
  constructor
  · intro h j hj
    have h1 := h j (List.mem_range.mpr hj)
    rw [cnfSat_shiftCnf] at h1
    have h2 : cnfSat (formClauses L D) (rowAt L D j v) = true := by
      unfold rowAt
      rw [← cnfSatAt_formClauses]
      exact h1
    unfold rowOK
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨rowAt_length L D j v, h2⟩
  · intro h j hj
    rw [List.mem_range] at hj
    rw [cnfSat_shiftCnf]
    have h1 := h j hj
    unfold rowOK at h1
    rw [Bool.and_eq_true, beq_iff_eq] at h1
    rw [cnfSatAt_formClauses]
    exact h1.2

/-- Cota de los literales de la CNF de las filas. -/
theorem rowsCnf_litsLt (L D T : Nat) :
    CnfLitsLt ((T + 1) * cfgLen L D) (rowsCnf L D T) := by
  intro C hC l hl
  rw [rowsCnf] at hC
  rcases List.mem_flatMap.mp hC with ⟨j, hj, hCj⟩
  rw [List.mem_range] at hj
  have h := CnfLitsLt_shiftCnf (formClauses_litsLt L D) C hCj l hl
  have hmul : (j + 1) * cfgLen L D ≤ (T + 1) * cfgLen L D :=
    Nat.mul_le_mul_right _ (by omega)
  have he : cfgLen L D + j * cfgLen L D = (j + 1) * cfgLen L D := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  omega

/-! ## 5. La ventana de una fila concreta -/

/-- `readBits` a partir de 0 recupera la palabra si su longitud es exactamente la ventana. -/
theorem readBits_zero_self {k : Nat} {v : Word} (h : v.length = k) : readBits k 0 v = v := by
  rw [← h]; exact readBits_self v

/-- **La ventana de la fila 1**: si `|a| = |b| = k`, leer `k` bits a partir de `k` en
`a ++ b` devuelve exactamente `b`. -/
theorem readBits_append_right {k : Nat} {a b : Word} (ha : a.length = k) (hb : b.length = k) :
    readBits k k (a ++ b) = b := by
  rw [readBits_shift]
  have hmap : (List.range k).map (fun i => (a ++ b).getD (k + i) false)
      = (List.range k).map (fun i => b.getD (0 + i) false) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [getD_append_right _ _ (by omega)]
    exact congrArg (fun j => b.getD j false) (by omega)
  rw [hmap, ← readBits_shift, ← hb]
  exact readBits_self b

/-! ## 5bis. Cláusulas que fuerzan una palabra (fila inicial) -/

/-- Cláusulas unitarias que fijan los bits de una palabra a partir de `off`. -/
def wordClauses (off : Nat) (w : Word) : Cnf :=
  (List.range w.length).map (fun i => [(off + i, w.getD i false)])

theorem clTrue_single_lit (i : Nat) (b : Bool) (v : Word) :
    clTrue [(i, b)] v = (v.getD i false == b) := by
  rw [clTrue_single]; rfl

/-- **La familia fuerza la palabra**: se satisface exactamente cuando la ventana coincide
bit a bit con `w`. -/
theorem wordClauses_sat (off : Nat) (w : Word) (v : Word) :
    cnfSat (wordClauses off w) v = true
      ↔ ∀ i, i < w.length → v.getD (off + i) false = w.getD i false := by
  unfold wordClauses cnfSat
  rw [List.all_map, List.all_eq_true]
  constructor
  · intro h i hi
    have h1 : clTrue [(off + i, w.getD i false)] v = true := h i (List.mem_range.mpr hi)
    rw [clTrue_single_lit, beq_iff_eq] at h1
    exact h1
  · intro h x hx
    rw [List.mem_range] at hx
    show clTrue [(off + x, w.getD x false)] v = true
    rw [clTrue_single_lit, h x hx]
    exact beq_self_eq_true _

/-- Dos ventanas que coinciden bit a bit tienen el mismo `readBits`. -/
theorem readBits_eq_of_agree {k off : Nat} {v w : Word}
    (h : ∀ i, i < k → v.getD (off + i) false = w.getD (off + i) false) :
    readBits k off v = readBits k off w :=
  readBits_congr off off h

/-- **La fila 0 queda forzada**: si las filas son válidas y la familia de palabras fija la
ventana 0 con `w` (de longitud `cfgLen`), entonces `w` es una fila válida. Es la primera
propiedad de *pegado* de la CNF del tableau. -/
theorem rowOK_of_wordClauses {L D T : Nat} {v w : Word}
    (hrows : cnfSat (rowsCnf L D T) v = true) (hw : w.length = cfgLen L D)
    (hforce : cnfSat (wordClauses 0 w) v = true) : rowOK L D w = true := by
  have h0 : rowOK L D (rowAt L D 0 v) = true := (cnfSat_rowsCnf.mp hrows) 0 (Nat.succ_pos T)
  have hagree : ∀ i, i < cfgLen L D → v.getD (0 + i) false = w.getD (0 + i) false := by
    intro i hi
    have := (wordClauses_sat 0 w v).mp hforce i (by omega)
    rw [Nat.zero_add] at this ⊢
    exact this
  have heq : rowAt L D 0 v = w := by
    unfold rowAt
    rw [Nat.zero_mul, readBits_eq_of_agree hagree, readBits_zero_self hw]
  rw [← heq]
  exact h0

/-! ## 6. No vacuidad: instancias sobre la fila de juguete -/

/-- La fila de juguete (`L = 2`, `D = 1`, `cfgLen = 32`) tiene literales por debajo de 32. -/
example : CnfLitsLt 32 (formClauses 2 1) := formClauses_litsLt 2 1

/-- **Instancia de `wordClauses_sat`**: la familia que fija la fila de juguete queda
satisfecha por la propia fila de juguete. -/
example : cnfSat (wordClauses 0 (encCfg 2 1 exCfg)) (encCfg 2 1 exCfg) = true := by
  rw [wordClauses_sat]
  intro i _
  rw [Nat.zero_add]

/-- **Instancia de la ventana**: la fila 0 de la fila de juguete es la fila de juguete. -/
example : cnfSatAt 0 (formClauses 2 1) (encCfg 2 1 exCfg) = true := by
  have hlen : (encCfg 2 1 exCfg).length = cfgLen 2 1 := encCfg_length 2 1 exCfg
  rw [cnfSatAt_formClauses_iff, readBits_zero_self hlen]
  exact rowOK_enc exCfg_wf

/-- **Instancia del desplazamiento**: la misma familia desplazada 32 posiciones queda
satisfecha por la segunda copia de la fila de juguete. -/
example : cnfSat (shiftCnf 32 (formClauses 2 1))
      ((encCfg 2 1 exCfg) ++ (encCfg 2 1 exCfg)) = true := by
  have hlen : (encCfg 2 1 exCfg).length = 32 := by rw [encCfg_length]; decide
  have hcfg : cfgLen 2 1 = 32 := by decide
  rw [cnfSat_shiftCnf]
  exact (cnfSatAt_formClauses_iff 2 1 32 _).mpr
    (by rw [hcfg, readBits_append_right hlen hlen]; exact rowOK_enc exCfg_wf)

end Riveros.Cx
