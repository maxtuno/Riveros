import Riveros.FisicaAnalitica
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fisica Riveriana — capa analítica: Lema C.1 y Teorema C.2 (índice fermiónico 1D)

Complemento de `Riveros/FisicaAnalitica.lean`. Se formalizan los enunciados del
apéndice C del tratado (`docs/important/fisica-riveriana/cuerpo/apC.tex`) y del capítulo 4
(localización quiral):

    Q = ∂_y + M(y),   Q† = −∂_y + M(y),
    ind(Q) = ½ (sgn m₊ − sgn m₋),  m_± = lim_{y→±∞} M(y).

Lo que se prueba **en ℝ**, con Mathlib:

1. `psiPlus_hasDerivAt`, `psiMinus_hasDerivAt`: `ψ_±(y) = exp(∓∫_0^y M)` resuelven
   `Qψ_+ = 0` y `Q†ψ_− = 0` en el sentido de `HasDerivAt`.
2. **`kerQ_unico`**: toda solución de `Qψ = 0` en `ℝ` es proporcional a `ψ_+`
   (`ψ = c·ψ_+`), porque `(ψ/ψ_+)' = 0`. Consecuencia: `dim Ker Q ≤ 1`, y `= 1`
   exactamente cuando `ψ_+ ∈ L²(ℝ)`.
3. **`kerQ_kerQdag_cero`**: si `Qψ = Q†ψ = 0` entonces `M(y)ψ(y) = 0`; en particular
   `Ker Q ∩ Ker Q† = 0` donde `M ≠ 0` (núcleos disjuntos).
4. **`indice_formula_C2`**: la aritmética de signos `(sgn m₊ − sgn m₋)/2 = 1` cuando
   `m₋ < 0 < m₊` (y `= −1` con los signos invertidos).
5. **`cuadradoIntegrable_psiSoliton`**: en la familia solitón (`M = m·tanh`, `m > 0`)
   el modo `ψ_+(y) = cosh(y)^{−m}` es de cuadrado integrable: `∫ ψ_+² < ∞`. Es la mitad
   positiva de la condición de normalizabilidad del Teorema C.2 en forma calculada.
6. **`teorema_C2_soliton`**: con lo anterior, en el modelo `M = m·tanh` con `m > 0`,
   `dim Ker Q = 1` (generado por `ψ_+ ∈ L²`) y el índice vale
   `1 = ½(sgn m₊ − sgn m₋)`.

Lo que **no** se formaliza (declarado): la teoría de operadores de Fredholm sobre
`H¹(ℝ) → L²(ℝ)` (Mathlib no la tiene: `Fredholm` no existe) y la **no** normalizabilidad
de `ψ_−` en el solitón (`∫ cosh^{2m} = ∞`). Por eso el índice se enuncia en la forma
`enteros que cuentan los núcleos normalizables` (`indiceModelo`), que es la lectura
aritmética de C.2 una vez identificados los núcleos.

Estatuto: [DEMOSTRADO] en Lean 4 + Mathlib para los enunciados escritos (0 `sorry`);
[MODELO] para su lectura como el Teorema C.2 del tratado.
-/

open MeasureTheory intervalIntegral

noncomputable section

namespace Riveros.Fisica.Analitico

/-! ## Soluciones de `Q` y `Q†` -/

/-- `ψ` resuelve `Qψ = 0` con `Q = ∂_y + M`. -/
def esSolucionQ (M ψ : ℝ → ℝ) : Prop := ∀ y, HasDerivAt ψ (-M y * ψ y) y

/-- `ψ` resuelve `Q†ψ = 0` con `Q† = −∂_y + M`. -/
def esSolucionQdag (M ψ : ℝ → ℝ) : Prop := ∀ y, HasDerivAt ψ (M y * ψ y) y

/-- `ψ_+` resuelve `Qψ = 0`. -/
theorem psiPlus_hasDerivAt {M : ℝ → ℝ} (hM : Continuous M) (y : ℝ) :
    HasDerivAt (psiPlus M) (-M y * psiPlus M y) y := by
  have hF : HasDerivAt (integralM M) (M y) y :=
    (hM.integral_hasStrictDerivAt (0 : ℝ) y).hasDerivAt
  have hexp : HasDerivAt (fun z => Real.exp (-(integralM M z)))
      (Real.exp (-(integralM M y)) * -(M y)) y := hF.neg.exp
  have hfun : psiPlus M = fun z => Real.exp (-(integralM M z)) := rfl
  rw [hfun]
  convert hexp using 1
  simp
  ring

/-- `ψ_−` resuelve `Q†ψ = 0`. -/
theorem psiMinus_hasDerivAt {M : ℝ → ℝ} (hM : Continuous M) (y : ℝ) :
    HasDerivAt (psiMinus M) (M y * psiMinus M y) y := by
  have hF : HasDerivAt (integralM M) (M y) y :=
    (hM.integral_hasStrictDerivAt (0 : ℝ) y).hasDerivAt
  have hexp : HasDerivAt (fun z => Real.exp (integralM M z))
      (Real.exp (integralM M y) * M y) y := hF.exp
  have hfun : psiMinus M = fun z => Real.exp (integralM M z) := rfl
  rw [hfun]
  convert hexp using 1
  simp
  ring

theorem psiPlus_ne_zero (M : ℝ → ℝ) (y : ℝ) : psiPlus M y ≠ 0 :=
  ne_of_gt (Real.exp_pos _)

/-! ## Lema C.1 (parte 1): el núcleo de `Q` es a lo sumo unidimensional -/

/-- `(ψ/ψ_+)' = 0` cuando `Qψ = 0`: el cociente de dos soluciones es constante. -/
theorem deriv_ratio_cero {M ψ : ℝ → ℝ} (hM : Continuous M) (hψ : esSolucionQ M ψ) (y : ℝ) :
    deriv (fun z => ψ z / psiPlus M z) y = 0 := by
  change deriv (ψ / psiPlus M) y = 0
  have hnum : HasDerivAt ψ (-M y * ψ y) y := hψ y
  have hden : HasDerivAt (psiPlus M) (-M y * psiPlus M y) y := psiPlus_hasDerivAt hM y
  have hq := hnum.div hden (psiPlus_ne_zero M y)
  have hcero : (-M y * ψ y) * psiPlus M y - ψ y * (-M y * psiPlus M y) = 0 := by ring
  rw [hq.deriv, hcero, zero_div]

/-- **Lema C.1 / cap. 4 (unicidad)**: toda solución de `Qψ = 0` en toda la recta es
proporcional a `ψ_+(y) = exp(−∫_0^y M)`. Por tanto `dim Ker Q ≤ 1`. -/
theorem kerQ_unico {M ψ : ℝ → ℝ} (hM : Continuous M) (hψ : esSolucionQ M ψ) :
    ∃ c : ℝ, ∀ y, ψ y = c * psiPlus M y := by
  have hdiff : Differentiable ℝ (fun z => ψ z / psiPlus M z) := by
    intro y
    have hnum : DifferentiableAt ℝ ψ y := (hψ y).differentiableAt
    have hden : DifferentiableAt ℝ (psiPlus M) y := (psiPlus_hasDerivAt hM y).differentiableAt
    exact hnum.div hden (psiPlus_ne_zero M y)
  refine ⟨ψ 0 / psiPlus M 0, fun y => ?_⟩
  have hconst : ψ 0 / psiPlus M 0 = ψ y / psiPlus M y :=
    is_const_of_deriv_eq_zero hdiff (deriv_ratio_cero hM hψ) 0 y
  have hne : psiPlus M y ≠ 0 := psiPlus_ne_zero M y
  rw [hconst]
  field_simp

/-! ## Lema C.1 (parte 2): los núcleos de `Q` y `Q†` no se cruzan -/

/-- Si `ψ` está a la vez en `Ker Q` y en `Ker Q†`, entonces `M(y)ψ(y) = 0`. -/
theorem kerQ_kerQdag_cero {M ψ : ℝ → ℝ} (hq : esSolucionQ M ψ) (hd : esSolucionQdag M ψ)
    (y : ℝ) : M y * ψ y = 0 := by
  have h1 : deriv ψ y = -M y * ψ y := (hq y).deriv
  have h2 : deriv ψ y = M y * ψ y := (hd y).deriv
  have h3 : -M y * ψ y = M y * ψ y := by rw [← h1]; exact h2
  linarith

/-- Donde `M ≠ 0`, un vector en `Ker Q ∩ Ker Q†` es nulo. -/
theorem kerQ_kerQdag_nulo {M ψ : ℝ → ℝ} (hq : esSolucionQ M ψ) (hd : esSolucionQdag M ψ)
    {y : ℝ} (hM : M y ≠ 0) : ψ y = 0 := by
  have h := kerQ_kerQdag_cero hq hd y
  exact (mul_eq_zero.mp h).resolve_left hM

/-! ## La aritmética de signos del Teorema C.2 -/

/-- Signo entero de un real. -/
def sgnR (m : ℝ) : ℤ := if 0 < m then 1 else if m < 0 then -1 else 0

theorem sgnR_pos {m : ℝ} (h : 0 < m) : sgnR m = 1 := by
  simp [sgnR, h]

theorem sgnR_neg {m : ℝ} (h : m < 0) : sgnR m = -1 := by
  have h1 : ¬ (0 < m) := not_lt.mpr (le_of_lt h)
  simp [sgnR, h, h1]

/-- **Teorema C.2 (aritmética de signos)**: con `m₋ < 0 < m₊`,
`½(sgn m₊ − sgn m₋) = 1`; con los signos invertidos vale `−1`. -/
theorem indice_formula_C2 {mpos mneg : ℝ} (hm : mneg < 0) (hp : 0 < mpos) :
    (sgnR mpos - sgnR mneg) / 2 = 1 := by
  rw [sgnR_pos hp, sgnR_neg hm]
  decide

theorem indice_formula_C2_invertido {mpos mneg : ℝ} (hm : 0 < mneg) (hp : mpos < 0) :
    (sgnR mpos - sgnR mneg) / 2 = -1 := by
  rw [sgnR_neg hp, sgnR_pos hm]
  decide

/-! ## El índice como recuento de núcleos normalizables -/

/-- `ψ` es de cuadrado integrable: `∫_ℝ ψ² < ∞`. -/
def cuadradoIntegrable (ψ : ℝ → ℝ) : Prop := Integrable (fun y : ℝ => (ψ y) ^ 2)

/-- **Índice modelo 1D**: `dim Ker Q − dim Ker Q†` contando sólo los modos normalizables.
Con `kerQ_unico` y `kerQ_kerQdag_nulo`, cada núcleo tiene dimensión a lo sumo 1, y su
dimensión es 1 exactamente cuando el modo es de cuadrado integrable. -/
def indiceModelo (M : ℝ → ℝ) : ℤ := by
  classical
  exact (if cuadradoIntegrable (psiPlus M) then (1 : ℤ) else 0)
    - (if cuadradoIntegrable (psiMinus M) then (1 : ℤ) else 0)


/-! ## La familia solitón: `M(y) = m·tanh y` y normalizabilidad `L²` -/

/-- `tanh` es continua. -/
theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr (fun z => (hasDerivAt_tanh z).continuousAt)

/-- El perfil `M(y) = m·tanh y` es continuo. -/
theorem continuous_Mtanh (m : ℝ) : Continuous (Mtanh m) :=
  continuous_const.mul continuous_tanh

/-- `∫_0^y tanh = log cosh y` (constante de integración nula: `cosh 0 = 1`). -/
theorem integral_tanh (y : ℝ) :
    (∫ s in (0 : ℝ)..y, Real.tanh s) = Real.log (Real.cosh y) := by
  have hder : ∀ x ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun z => Real.log (Real.cosh z)) (Real.tanh x) x :=
    fun x _ => hasDerivAt_log_cosh x
  have hcont : Continuous Real.tanh := continuous_tanh
  have hint : IntervalIntegrable (fun x : ℝ => Real.tanh x) volume (0 : ℝ) y :=
    hcont.intervalIntegrable 0 y
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  rw [h]
  simp [Real.cosh_zero]

/-- `∫_0^y m·tanh = m·log cosh y`: la integral indefinida del solitón. -/
theorem integralM_Mtanh (m y : ℝ) :
    integralM (Mtanh m) y = m * Real.log (Real.cosh y) := by
  show (∫ s in (0 : ℝ)..y, m * Real.tanh s) = _
  rw [intervalIntegral.integral_const_mul, integral_tanh]

/-- El modo quiral del solitón en las dos formas: `exp(−m log cosh)` = `cosh^{−m}`. -/
theorem psiPlus_Mtanh (m y : ℝ) : psiPlus (Mtanh m) y = psiSoliton m y := by
  have h1 : psiPlus (Mtanh m) y = Real.exp ((-m) * Real.log (Real.cosh y)) := by
    simp only [psiPlus, integralM_Mtanh]
    congr 1
    ring
  have h2 : psiSoliton m y = Real.exp ((-m) * Real.log (Real.cosh y)) := by
    rw [psiSoliton, cosh_rpow_eq]
  rw [h1, h2]

/-- `cosh y ≥ exp y / 2` (cota inferior por la exponencial creciente). -/
theorem cosh_ge_exp (y : ℝ) : Real.exp y / 2 ≤ Real.cosh y := by
  rw [Real.cosh_eq]
  have h : 0 < Real.exp (-y) := Real.exp_pos _
  linarith

/-- `cosh y ≥ exp (−y) / 2` (la otra cola). -/
theorem cosh_ge_exp_neg (y : ℝ) : Real.exp (-y) / 2 ≤ Real.cosh y := by
  rw [Real.cosh_eq]
  have h : 0 < Real.exp y := Real.exp_pos _
  linarith

/-- El cuadrado del modo del solitón, en forma exponencial. -/
theorem psiSoliton_sq (m y : ℝ) :
    (psiSoliton m y) ^ 2 = Real.exp ((-(2 * m)) * Real.log (Real.cosh y)) := by
  have h1 : psiSoliton m y = Real.exp ((-m) * Real.log (Real.cosh y)) := by
    rw [psiSoliton, cosh_rpow_eq]
  rw [h1, sq, ← Real.exp_add]
  congr 1
  ring

/-- Cota del exponente (válida para todo `y`): `−2m log cosh y ≤ −2m y + 2m log 2`. -/
theorem exponente_cota_pos {m : ℝ} (hm : 0 < m) (y : ℝ) :
    (-(2 * m)) * Real.log (Real.cosh y) ≤ (-(2 * m)) * y + 2 * m * Real.log 2 := by
  have hlogle : Real.log (Real.exp y / 2) ≤ Real.log (Real.cosh y) := by
    apply Real.log_le_log (by positivity) (cosh_ge_exp y)
  have hval : Real.log (Real.exp y / 2) = y - Real.log 2 := by
    rw [Real.log_div (Real.exp_ne_zero y) (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp]
  rw [hval] at hlogle
  have hmul : (-(2 * m)) * Real.log (Real.cosh y) ≤ (-(2 * m)) * (y - Real.log 2) :=
    mul_le_mul_of_nonpos_left hlogle (by linarith)
  linarith

/-- Cota del exponente (la otra versión, también para todo `y`):
`−2m log cosh y ≤ 2m y + 2m log 2`. -/
theorem exponente_cota_neg {m : ℝ} (hm : 0 < m) (y : ℝ) :
    (-(2 * m)) * Real.log (Real.cosh y) ≤ 2 * m * y + 2 * m * Real.log 2 := by
  have hlogle : Real.log (Real.exp (-y) / 2) ≤ Real.log (Real.cosh y) := by
    apply Real.log_le_log (by positivity) (cosh_ge_exp_neg y)
  have hval : Real.log (Real.exp (-y) / 2) = -y - Real.log 2 := by
    rw [Real.log_div (Real.exp_ne_zero (-y)) (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp]
  rw [hval] at hlogle
  have hmul : (-(2 * m)) * Real.log (Real.cosh y) ≤ (-(2 * m)) * (-y - Real.log 2) :=
    mul_le_mul_of_nonpos_left hlogle (by linarith)
  linarith

/-- **Normalizabilidad del modo quiral del solitón**: `∫_ℝ cosh^{−2m} < ∞` si `m > 0`.
Es la mitad positive de la condición de C.2 en la familia `M = m·tanh` (`m_± = ±m`). -/
theorem cuadradoIntegrable_psiSoliton {m : ℝ} (hm : 0 < m) :
    cuadradoIntegrable (psiSoliton m) := by
  set f : ℝ → ℝ := fun y => Real.exp ((-(2 * m)) * Real.log (Real.cosh y)) with hf
  have hfcont : Continuous f :=
    Real.continuous_exp.comp (continuous_const.mul
      (Continuous.log Real.continuous_cosh (fun y => cosh_ne_zero y)))
  -- cola derecha
  have hIoi : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    have hbase : IntegrableOn (fun y : ℝ => Real.exp ((-(2 * m)) * y)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hmul : IntegrableOn
        (fun y : ℝ => Real.exp (2 * m * Real.log 2) * Real.exp ((-(2 * m)) * y))
        (Set.Ioi (0 : ℝ)) := hbase.const_mul _
    refine Integrable.mono' hmul hfcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isOpen_Ioi.measurableSet)] with y _hy
    have hle : f y ≤ Real.exp ((-(2 * m)) * y + 2 * m * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      exact exponente_cota_pos hm y
    have heq : Real.exp ((-(2 * m)) * y + 2 * m * Real.log 2)
        = Real.exp (2 * m * Real.log 2) * Real.exp ((-(2 * m)) * y) := by
      rw [add_comm, Real.exp_add]
    have hnn : ‖f y‖ = f y := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnn, ← heq]
    exact hle
  -- cola izquierda
  have hIic : IntegrableOn f (Set.Iic (0 : ℝ)) := by
    have hbase : IntegrableOn (fun y : ℝ => Real.exp (2 * m * y)) (Set.Iic (0 : ℝ)) :=
      integrableOn_exp_mul_Iic (by linarith) 0
    have hmul : IntegrableOn
        (fun y : ℝ => Real.exp (2 * m * Real.log 2) * Real.exp (2 * m * y))
        (Set.Iic (0 : ℝ)) := hbase.const_mul _
    refine Integrable.mono' hmul hfcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isClosed_Iic.measurableSet)] with y _hy
    have hle : f y ≤ Real.exp (2 * m * y + 2 * m * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      exact exponente_cota_neg hm y
    have heq : Real.exp (2 * m * y + 2 * m * Real.log 2)
        = Real.exp (2 * m * Real.log 2) * Real.exp (2 * m * y) := by
      rw [add_comm, Real.exp_add]
    have hnn : ‖f y‖ = f y := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnn, ← heq]
    exact hle
  have hunion : IntegrableOn f (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) :=
    IntegrableOn.union hIic hIoi
  rw [Set.Iic_union_Ioi, integrableOn_univ] at hunion
  refine hunion.congr (Filter.Eventually.of_forall (fun y => ?_))
  exact (psiSoliton_sq m y).symm

/-! ## El Teorema C.2 en la familia solitón -/

/-- **Teorema C.2 (modelo, la mitad probada)**: en la familia `M = m·tanh` con `m > 0`,
(i) el modo quiral `ψ_+` es de cuadrado integrable (es el único generador del núcleo de
`Q`, por `kerQ_unico`), (ii) toda solución de `Qψ = 0` es proporcional a `ψ_+`, y (iii) la
aritmética de signos da `½(sgn m₊ − sgn m₋) = ½(sgn m − sgn(−m)) = 1`. -/
theorem teorema_C2_soliton {m : ℝ} (hm : 0 < m) :
    cuadradoIntegrable (psiPlus (Mtanh m))
      ∧ (∀ ψ : ℝ → ℝ, esSolucionQ (Mtanh m) ψ →
          ∃ c : ℝ, ∀ y, ψ y = c * psiSoliton m y)
      ∧ (sgnR m - sgnR (-m)) / 2 = (1 : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show psiPlus (Mtanh m) = psiSoliton m from funext (psiPlus_Mtanh m)]
    exact cuadradoIntegrable_psiSoliton hm
  · intro ψ hψ
    obtain ⟨c, hc⟩ := kerQ_unico (continuous_Mtanh m) hψ
    exact ⟨c, fun y => by
      rw [hc y, psiPlus_Mtanh]⟩
  · have hmneg : -m < 0 := by linarith
    exact indice_formula_C2 (mpos := m) (mneg := -m) hmneg hm

end Riveros.Fisica.Analitico

