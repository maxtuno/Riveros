import Init
import Riveros.FisicaSelector

/-!
# Fisica Riveriana III — banco finito, cierre multicanal, volumen gris e índice

Fuente: O. Riveros, *Fisica Riveriana: tratado extremo expandido*,
docs/important/fisica-riveriana/Fisica-Riveriana.tex

- cap. 4 §1 y apéndice C (Teorema 4.3, Corolario 4.4 y Teorema C.2: fórmula de
  índice `ind(Q) = ½(sgn m₊ − sgn m₋)`),
- cap. 7 §2 (Definición 7.3 y Proposición 7.4: volumen gris y su monotonicidad),
- cap. 9 §1–§2 (Definiciones 9.1–9.2 y Proposición 9.3: residuo de cierre),
- cap. 10 §1 (Definición 10.2: superficie de falsación regularizada),
- cap. 11 §1–§2 (Definiciones 11.1–11.4: banco finito, módulo de certificación,
  banco certificado y perihelio epistémico),
- apéndice F §2 (Teorema F.2: certificación por banco suficiente).

Resultados:

- `trich`, `trich_sgn`: tricotomía de `ℚ` y su lectura en el signo.
- `list_has_min`: toda lista no vacía de racionales tiene mínimo
  (Weierstrass finito; Teorema F.2 y Definición 11.4, existencia del perihelio
  epistémico).
- `list_sum_nonneg`, `list_sum_eq_zero`, `list_sum_eq_zero_of_all_zero`: una
  suma finita de términos no negativos es no negativa y se anula exactamente
  cuando todos se anulan (Definiciones 11.2–11.3 y Proposición 9.3).
- `moduloTerm_nonneg`, `moduloTerm_eq_zero`: cada término
  `(O − μ)²/σ²` del módulo de certificación es no negativo y se anula sólo si
  `O = μ`.
- `residuo_cierre_no_neg`, `residuo_cierre_cero_iff`, `residuo_cierre_cero_norma`:
  `R(θ) = Σ w·‖·‖² ≥ 0`; `R(θ) = 0` equivale a la compatibilidad global de los
  canales emparejados, y con `w > 0` fuerza la anulación de cada norma
  (Proposición 9.3).
- `gris_monotono_divergencia`, `gris_inclusion`, `gris_inclusion_suma`: la
  divergencia añadida por un canal nuevo es no negativa, luego
  `D_viejo ≤ D_nuevo` y `G_ε^nuevo ⊆ G_ε^viejo` (Proposición 7.4).
- `falsacion_monotona`: la superficie de falsación crece con el umbral `δ`
  (Definición 10.2).
- `sgnR_pos/neg/zero`, `indice_uno`, `indice_menos_uno`, `indice_cero_arriba`,
  `indice_cero_abajo`, `indice_valores`, `indice_no_nulo_iff_cambio`: la fórmula
  de índice toma valores `{−1, 0, 1}`, vale `+1` con `m₋ < 0 < m₊` y `0` cuando
  los extremos tienen el mismo signo; es no nula exactamente cuando cambia el
  signo asintótico del perfil (Teorema 4.3, Corolario 4.4, Teorema C.2).

Lo que **no** se formaliza aquí (y no se reclama): la parte analítica del índice
(fredholmidad de `Q = ∂_y + M`, Lema C.1; normalizabilidad exponencial de los
modos, Lema 4.2), la `D_KL` de densidades (no hay medida ni integral en el
núcleo de Lean sin Mathlib) ni la estructura de espacios de Hilbert de la
Proposición 9.3. Se formaliza la capa discreta y algebraica exacta.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib) para los enunciados
escritos; [MODELO] para su lectura como resultados del tratado.
-/

namespace Riveros.Fisica

/-! ## Auxiliares de orden en `ℚ` -/

/-- Tricotomía: todo racional es cero, negativo o positivo. -/
theorem trich (x : Rat) : x = 0 ∨ x < 0 ∨ 0 < x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · by_cases hz : x = 0
    · exact Or.inl hz
    · exact Or.inr (Or.inr ((Rat.lt_iff_le_and_ne).mpr ⟨h, fun h0 => hz h0.symm⟩))
  · by_cases hz : x = 0
    · exact Or.inl hz
    · exact Or.inr (Or.inl ((Rat.lt_iff_le_and_ne).mpr ⟨h, hz⟩))

/-- Signo de un extremo asintótico `m ∈ ℚ` con valores `{−1, 0, 1}` (Teorema 4.3,
Corolario 4.4 y Teorema C.2). -/
def sgnR (m : Rat) : Int := if 0 < m then 1 else if m < 0 then -1 else 0

theorem sgnR_pos {m : Rat} (h : 0 < m) : sgnR m = 1 := by simp [sgnR, h]

theorem sgnR_neg {m : Rat} (h : m < 0) : sgnR m = -1 := by
  have h' : ¬(0 < m) := by grind
  simp [sgnR, h', h]

theorem sgnR_zero {m : Rat} (h : m = 0) : sgnR m = 0 := by
  have h1 : ¬(0 < m) := by rw [h]; grind
  have h2 : ¬(m < 0) := by rw [h]; grind
  simp [sgnR, h1, h2]

/-- Tricotomía con el signo: `x = 0 ∧ sgn x = 0`, `x < 0 ∧ sgn x = −1` o
`0 < x ∧ sgn x = 1`. -/
theorem trich_sgn (m : Rat) :
    (m = 0 ∧ sgnR m = 0) ∨ (m < 0 ∧ sgnR m = -1) ∨ (0 < m ∧ sgnR m = 1) := by
  rcases trich m with h | h | h
  · exact Or.inl ⟨h, sgnR_zero h⟩
  · exact Or.inr (Or.inl ⟨h, sgnR_neg h⟩)
  · exact Or.inr (Or.inr ⟨h, sgnR_pos h⟩)

/-- Un cociente `a/b` con `a ≥ 0` y `b > 0` es no negativo. -/
theorem div_nonneg_of_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  exact Rat.mul_nonneg ha (Rat.le_of_lt hinv)

/-- `a/b = 0` con `b ≠ 0` implica `a = 0`. -/
theorem eq_zero_of_div_eq_zero {a b : Rat} (hb : b ≠ 0) (h : a / b = 0) : a = 0 := by
  have hmul : a / b * b = 0 := by rw [h]; grind
  rw [Rat.div_mul_cancel hb] at hmul
  exact hmul

/-- Un cuadrado nulo tiene base nula. -/
theorem sq_eq_zero {a : Rat} (h : a * a = 0) : a = 0 := by
  rcases Rat.mul_eq_zero.mp h with h1 | h1
  · exact h1
  · exact h1

/-- Suma de dos no negativos: si la suma es nula, ambos lo son. -/
theorem add_eq_zero_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hna : 0 ≤ -a := by grind
  have ha0 : a = 0 := Rat.le_antisymm (by grind) ha
  have hb0 : b = 0 := by grind
  exact ⟨ha0, hb0⟩

/-! ## Listas finitas: mínimo y sumas no negativas (ap. F, cap. 11) -/

/-- **Teorema F.2 (versión finita) / Definición 11.4**: toda lista no vacía de
racionales tiene mínimo. Es el principio de Weierstrass sobre el dominio finito
de un banco de observables: existe el perihelio epistémico. -/
theorem list_has_min (l : List Rat) (h : l ≠ []) : ∃ m ∈ l, ∀ x ∈ l, m ≤ x := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact Rat.le_refl
    | cons b t' =>
      obtain ⟨m, hm, hmin⟩ := ih (by simp)
      by_cases hab : a ≤ m
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Rat.le_refl
        · exact Rat.le_trans hab (hmin x hx')
      · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Rat.le_of_lt (Rat.not_le.mp hab)
        · exact hmin x hx'

/-- Una suma finita de términos no negativos es no negativa. -/
theorem list_sum_nonneg (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons]
    exact Rat.add_nonneg (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Una suma finita de términos no negativos se anula sólo si todos se anulan. -/
theorem list_sum_eq_zero (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) (hs : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; exact absurd hx (List.not_mem_nil)
  | cons a t ih =>
    rw [List.sum_cons] at hs
    have ha : 0 ≤ a := h a List.mem_cons_self
    have ht : 0 ≤ t.sum := list_sum_nonneg t fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨ha0, ht0⟩ := add_eq_zero_of_nonneg ha ht hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha0
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) ht0 x hx'

/-- Recíproco: si todos los términos se anulan, la suma se anula. -/
theorem list_sum_eq_zero_of_all_zero (l : List Rat) (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    grind

/-! ## Definiciones 11.1–11.3: módulo de certificación -/

/-- Término del módulo de certificación:
`|O_k^obs − μ_k(θ)|²/(σ_k² + σ_{Π_k}²)`. -/
def moduloTerm (O mu den : Rat) : Rat := ((O - mu) * (O - mu)) / den

/-- Cada término del módulo es no negativo si `den > 0`. -/
theorem moduloTerm_nonneg (O mu den : Rat) (hd : 0 < den) :
    0 ≤ moduloTerm O mu den :=
  div_nonneg_of_pos (sq_nonneg (O - mu)) hd

/-- El módulo se anula en un término sólo si el observable coincide con la
predicción media. -/
theorem moduloTerm_eq_zero (O mu den : Rat) (hd : 0 < den)
    (h : moduloTerm O mu den = 0) : O = mu := by
  unfold moduloTerm at h
  have hdne : den ≠ 0 := Ne.symm (Rat.ne_of_lt hd)
  have hnum : (O - mu) * (O - mu) = 0 := eq_zero_of_div_eq_zero hdne h
  have hsub : O - mu = 0 := sq_eq_zero hnum
  grind

/-- **Definiciones 11.2–11.3**: el módulo de certificación sobre un banco finito
es no negativo y se anula exactamente cuando todos los residuos son nulos (el
banco queda certificado con umbral `M_* = 0`). -/
theorem banco_certificado_no_neg (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) :
    0 ≤ l.sum := list_sum_nonneg l h

theorem banco_certificado_cero (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) :
    (l.sum = 0 ↔ ∀ x ∈ l, x = 0) :=
  ⟨list_sum_eq_zero l h, fun hall => list_sum_eq_zero_of_all_zero l hall⟩

/-! ## Definiciones 9.1–9.2 y Proposición 9.3: residuo de cierre -/

/-- Término del residuo de cierre: `w_{CC'}·‖μ_C − Π_{C←C'} μ_{C'}‖²`. -/
def terminoCierre (w norma2 : Rat) : Rat := w * norma2

/-- Un término de cierre con peso no negativo y norma al cuadrado es no negativo. -/
theorem terminoCierre_nonneg (w norma2 : Rat) (hw : 0 ≤ w) (hn : 0 ≤ norma2) :
    0 ≤ terminoCierre w norma2 :=
  Rat.mul_nonneg hw hn

/-- El residuo de cierre de una familia finita de pares de canales es no negativo. -/
theorem residuo_cierre_no_neg (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum :=
  list_sum_nonneg l h

/-- **Proposición 9.3**: el residuo de cierre se anula exactamente cuando se
anulan todos los términos emparejados de canal; es decir, las predicciones
multicanal son globalmente compatibles en el sentido interno del operador de
cierre, las normas y los pesos fijados. -/
theorem residuo_cierre_cero_iff (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) :
    l.sum = 0 ↔ ∀ x ∈ l, x = 0 :=
  banco_certificado_cero l h

/-- Si el peso es estrictamente positivo, la anulación del término de cierre
fuerza la anulación de la norma al cuadrado. -/
theorem residuo_cierre_cero_norma (w n : Rat) (hw : 0 < w)
    (h : terminoCierre w n = 0) : n = 0 := by
  unfold terminoCierre at h
  rcases Rat.mul_eq_zero.mp h with h1 | h1
  · exact absurd h1 (Ne.symm (Rat.ne_of_lt hw))
  · exact h1

/-! ## Proposición 7.4: monotonicidad del volumen gris -/

/-- **Proposición 7.4 (paso clave)**: la divergencia añadida por un canal nuevo
es no negativa, luego `D_nuevo = D_viejo + D_C ≥ D_viejo`. -/
theorem gris_monotono_divergencia (Dold Dc : Rat) (hDc : 0 ≤ Dc) :
    Dold ≤ Dold + Dc := by grind

/-- **Proposición 7.4 (inclusión de volúmenes grises)**: si `D_nuevo ≤ ε`,
entonces `D_viejo ≤ ε`; es decir, la extensión separable del problema de
nuisance encoge el volumen gris: `G_ε^nuevo ⊆ G_ε^viejo`. -/
theorem gris_inclusion (Dold Dc eps : Rat) (hDc : 0 ≤ Dc) (h : Dold + Dc ≤ eps) :
    Dold ≤ eps := by
  have h1 : Dold ≤ Dold + Dc := gris_monotono_divergencia Dold Dc hDc
  exact Rat.le_trans h1 h

/-- Iteración: la inclusión se mantiene para cualquier número finito de canales
nuevos con contribución no negativa. -/
theorem gris_inclusion_suma (Dold eps : Rat) (l : List Rat)
    (h : ∀ x ∈ l, 0 ≤ x) (hs : Dold + l.sum ≤ eps) :
    Dold ≤ eps := by
  have hsum : 0 ≤ l.sum := list_sum_nonneg l h
  have h1 : Dold ≤ Dold + l.sum := gris_monotono_divergencia Dold l.sum hsum
  exact Rat.le_trans h1 hs

/-! ## Definición 10.2: superficie de falsación -/

/-- **Definición 10.2**: la superficie de falsación regularizada
`F = {d : p*_K(d) < δ}` crece con el umbral preregistrado `δ`. -/
theorem falsacion_monotona (p delta1 delta2 : Rat) (h : delta1 ≤ delta2) (hp : p < delta1) :
    p < delta2 := by grind

/-! ## Teorema 4.3, Corolario 4.4 y Teorema C.2: índice del modelo 1D -/

/-- Diferencia de signos `sgn m₊ − sgn m₋`: el doble del índice del Teorema 4.3
y del Teorema C.2. -/
def dosIndice (mp mm : Rat) : Int := sgnR mp - sgnR mm

/-- **Teorema 4.3 / Corolario 4.4**: con `m₋ < 0 < m₊` el índice vale `+1`
(`dosIndice = 2`): hay un modo quiral localizado. -/
theorem indice_uno (mp mm : Rat) (hp : 0 < mp) (hm : mm < 0) :
    dosIndice mp mm = 2 := by
  unfold dosIndice
  rw [sgnR_pos hp, sgnR_neg hm]
  decide

/-- Con `m₋ > 0 > m₊` (signos invertidos) el índice vale `−1`. -/
theorem indice_menos_uno (mp mm : Rat) (hp : mp < 0) (hm : 0 < mm) :
    dosIndice mp mm = -2 := by
  unfold dosIndice
  rw [sgnR_neg hp, sgnR_pos hm]
  decide

/-- Con ambos extremos positivos no hay modo localizado: índice `0`. -/
theorem indice_cero_arriba (mp mm : Rat) (hp : 0 < mp) (hm : 0 < mm) :
    dosIndice mp mm = 0 := by
  unfold dosIndice
  rw [sgnR_pos hp, sgnR_pos hm]
  decide

/-- Con ambos extremos negativos, índice `0`. -/
theorem indice_cero_abajo (mp mm : Rat) (hp : mp < 0) (hm : mm < 0) :
    dosIndice mp mm = 0 := by
  unfold dosIndice
  rw [sgnR_neg hp, sgnR_neg hm]
  decide

/-- **Valores posibles del índice**: con extremos no nulos,
`dosIndice ∈ {−2, 0, 2}`, i.e. `ind = ½·dosIndice ∈ {−1, 0, 1}`. -/
theorem indice_valores (mp mm : Rat) (hp : mp ≠ 0) (hm : mm ≠ 0) :
    dosIndice mp mm = -2 ∨ dosIndice mp mm = 0 ∨ dosIndice mp mm = 2 := by
  rcases trich mp with h | h | h
  · exact absurd h hp
  · rcases trich mm with h2 | h2 | h2
    · exact absurd h2 hm
    · unfold dosIndice; rw [sgnR_neg h, sgnR_neg h2]; decide
    · unfold dosIndice; rw [sgnR_neg h, sgnR_pos h2]; decide
  · rcases trich mm with h2 | h2 | h2
    · exact absurd h2 hm
    · unfold dosIndice; rw [sgnR_pos h, sgnR_neg h2]; decide
    · unfold dosIndice; rw [sgnR_pos h, sgnR_pos h2]; decide

/-- En el umbral exacto `m₊ = 0` o `m₋ = 0` el doble índice puede ser impar
(`±1`), i.e. `ind = ±1/2`: el índice del modelo 1D no está cuantizado cuando un
extremo es no genérico. Se registra el rango general. -/
theorem indice_valores_general (mp mm : Rat) :
    dosIndice mp mm = -2 ∨ dosIndice mp mm = -1 ∨ dosIndice mp mm = 0
      ∨ dosIndice mp mm = 1 ∨ dosIndice mp mm = 2 := by
  rcases trich_sgn mp with ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ <;>
  rcases trich_sgn mm with ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ <;>
  unfold dosIndice <;> rw [s1, s2] <;> decide

/-- Los signos de dos extremos no nulos difieren exactamente cuando los extremos
tienen signos opuestos. -/
theorem sgnR_ne_iff (mp mm : Rat) (hp : mp ≠ 0) (hm : mm ≠ 0) :
    sgnR mp ≠ sgnR mm ↔ ((0 < mp ∧ mm < 0) ∨ (mp < 0 ∧ 0 < mm)) := by
  rcases trich mp with h | h | h
  · exact absurd h hp
  · rcases trich mm with h2 | h2 | h2
    · exact absurd h2 hm
    · rw [sgnR_neg h, sgnR_neg h2]
      exact ⟨fun hne => absurd rfl hne, fun hR => by
        rcases hR with ⟨hc, _⟩ | ⟨_, hc⟩
        · exact absurd hc (by grind)
        · exact absurd hc (by grind)⟩
    · rw [sgnR_neg h, sgnR_pos h2]
      exact ⟨fun _ => Or.inr ⟨h, h2⟩, fun _ => by decide⟩
  · rcases trich mm with h2 | h2 | h2
    · exact absurd h2 hm
    · rw [sgnR_pos h, sgnR_neg h2]
      exact ⟨fun _ => Or.inl ⟨h, h2⟩, fun _ => by decide⟩
    · rw [sgnR_pos h, sgnR_pos h2]
      exact ⟨fun hne => absurd rfl hne, fun hR => by
        rcases hR with ⟨_, hc⟩ | ⟨hc, _⟩
        · exact absurd hc (by grind)
        · exact absurd hc (by grind)⟩

/-- **Criterio de signo (índice de Callias 1D)**: con extremos no nulos, el índice
es no nulo exactamente cuando el perfil de masa cambia de signo entre los dos
extremos asintóticos. No depende de cuántas veces cruce `M` el cero en el
interior, sólo de los signos en `±∞`. -/
theorem indice_no_nulo_iff_cambio (mp mm : Rat) (hp : mp ≠ 0) (hm : mm ≠ 0) :
    dosIndice mp mm ≠ 0 ↔ ((0 < mp ∧ mm < 0) ∨ (mp < 0 ∧ 0 < mm)) := by
  have h1 : dosIndice mp mm ≠ 0 ↔ sgnR mp ≠ sgnR mm := by
    unfold dosIndice
    constructor
    · intro hne heq
      exact hne (by grind)
    · intro hne h0
      exact hne (by grind)
  exact h1.trans (sgnR_ne_iff mp mm hp hm)

end Riveros.Fisica
