import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Fisica Riveriana — capa analítica (requiere Mathlib)

Complemento de `Riveros.Fisica*` (capa algebraica y discreta en `ℚ`/`ℤ`, núcleo de
Lean, sin Mathlib). Aquí se formalizan los enunciados **analíticos** del tratado
`docs/important/fisica-riveriana/Fisica-Riveriana.tex` que necesitan `ℝ`,
derivadas e integrales.

Este fichero **no** forma parte del paquete `riveros` (`lakefile.toml` no declara
Mathlib: `lake build` compila sólo `Riveros/*.lean`). Se compila aparte, con
Mathlib de `.lean-packages` (offline):

```powershell
python tools/mathlib_check.py -o analitico/FisicaAnalitica.olean analitico/FisicaAnalitica.lean
python tools/mathlib_check.py analitico/check_axioms_analitico.lean
```

Resultados:

- **Lema 3.5 (régimen BPS)**: con `U = ½W'²` y la ecuación de pared de Bogomolny
  `Φ'_* = W'(Φ_*)`, el operador normal `L_⊥ = −∂² + U''(Φ_*)` factoriza como
  `L_⊥ = Q Q†` con `Q = ∂_y + W''(Φ_*)`. Se prueba en tres piezas:
  `hasDerivAt_Upot` (`U' = W'W''`), `Upot_dos` (`U'' = (W'')² + W'W'''`) y
  **`bps_factorizacion`** (identidad de operadores, con la regla de la cadena
  `(W''∘Φ)' = (W'''∘Φ)·Φ' = W'''W'` del término `U''(Φ)`).
- **Lema 4.2 (modos cero explícitos)**: `ψ_+(y) = exp(−∫_0^y M)`,
  `ψ_−(y) = exp(∫_0^y M)` resuelven `Qψ_+ = 0` y `Q†ψ_− = 0` con
  `Q = ∂_y + M`, `Q† = −∂_y + M` (`psiPlus_zero`, `psiMinus_zero`), usando el
  teorema fundamental del cálculo (`Continuous.deriv_integral`).
- **Caso solitón** (`M(y) = m·tanh y`): `ψ_+(y) = cosh(y)^{−m}` resuelve `Qψ_+ = 0`
  (`psiSoliton_zero`), y `Φ(y) = −tanh y` satisface la ecuación de Bogomolny con
  `W'(φ) = φ² − 1` (`bogomolny_tanh`, Teo. 3.6 / pared de Bogomolny).
- **Cap. 5 §1 (softmax)**: la parametrización `θ(q) = (e^{q¹}, e^{q²}, 1)/Σ` cae en
  el interior del simplex (`softmaxR_pos`, `softmaxR_suma`), recupera `e^{q^i}` como
  razón `θ_i/θ_3` (`softmaxR_razon_*`) y es inyectiva (`softmaxR_inyectiva`): es la
  versión en `ℝ` de `Riveros.Fisica.simplex` con `a = e^{q¹}`, `b = e^{q²}`, `c = 1`.

Lo que sigue **fuera** (declarado, no reclamado): Fredholmidad e índice de `Q`
(Lema C.1, Teo. C.2: exige teoría de operadores de Fredholm, ausente en Mathlib),
normalizabilidad `L²` de `ψ_±` (integral de `exp(−2∫M)`: exige estimaciones
asintóticas), reducción de Schur con gap (ap. D), `D_KL` de densidades (ap. F/K),
seguimiento adiabático (Teo. 5.15).

Estatuto: [DEMOSTRADO] en Lean 4 + Mathlib para los enunciados escritos (0 `sorry`;
`#print axioms` de las 37 declaraciones: sólo `propext`, `Classical.choice`,
`Quot.sound`); [MODELO] para su lectura como los resultados del tratado.
-/

open MeasureTheory intervalIntegral

noncomputable section

namespace Riveros.Fisica.Analitico

/-! ## Utilidades hiperbólicas -/

theorem cosh_ne_zero (y : ℝ) : Real.cosh y ≠ 0 := ne_of_gt (Real.cosh_pos y)

/-- Derivada de `tanh`: `(tanh)' = 1 − tanh²`. -/
theorem hasDerivAt_tanh (y : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
  have h1 : HasDerivAt Real.sinh (Real.cosh y) y := Real.hasDerivAt_sinh y
  have h2 : HasDerivAt Real.cosh (Real.sinh y) y := Real.hasDerivAt_cosh y
  have h3 : HasDerivAt (fun z => Real.sinh z / Real.cosh z)
      ((Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y) / (Real.cosh y) ^ 2) y :=
    h1.div h2 (cosh_ne_zero y)
  have hfun : (fun z => Real.sinh z / Real.cosh z) = Real.tanh :=
    funext fun z => (Real.tanh_eq_sinh_div_cosh z).symm
  rw [hfun] at h3
  have hval : (Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y) / (Real.cosh y) ^ 2
      = 1 - Real.tanh y ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [hval] at h3
  exact h3

/-- Derivada de `log ∘ cosh`: `tanh`. -/
theorem hasDerivAt_log_cosh (y : ℝ) :
    HasDerivAt (fun z => Real.log (Real.cosh z)) (Real.tanh y) y := by
  have h1 : HasDerivAt (fun z => Real.cosh z) (Real.sinh y) y := Real.hasDerivAt_cosh y
  have h2 : HasDerivAt (fun z => Real.log (Real.cosh z)) (Real.sinh y / Real.cosh y) y :=
    h1.log (cosh_ne_zero y)
  rw [← Real.tanh_eq_sinh_div_cosh] at h2
  exact h2

/-- `cosh^p = exp(p·log cosh)` para `cosh > 0`. -/
theorem cosh_rpow_eq (p y : ℝ) :
    (Real.cosh y) ^ p = Real.exp (p * Real.log (Real.cosh y)) := by
  rw [Real.rpow_def_of_pos (Real.cosh_pos y)]
  congr 1
  ring

/-! ## Lema 4.2: modos cero explícitos -/

/-- Integral indefinida `y ↦ ∫_0^y M`. -/
def integralM (M : ℝ → ℝ) : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, M s

/-- Candidato quiral `ψ_+(y) = exp(−∫_0^y M)` del Lema 4.2. -/
def psiPlus (M : ℝ → ℝ) : ℝ → ℝ := fun y => Real.exp (-(integralM M y))

/-- Candidato quiral `ψ_−(y) = exp(∫_0^y M)` del Lema 4.2. -/
def psiMinus (M : ℝ → ℝ) : ℝ → ℝ := fun y => Real.exp (integralM M y)

theorem integralM_deriv {M : ℝ → ℝ} (hM : Continuous M) (y : ℝ) :
    deriv (integralM M) y = M y :=
  Continuous.deriv_integral M hM (0 : ℝ) y

theorem psiPlus_deriv {M : ℝ → ℝ} (hM : Continuous M) (y : ℝ) :
    deriv (psiPlus M) y = -M y * psiPlus M y := by
  have hF : HasDerivAt (integralM M) (M y) y :=
    (hM.integral_hasStrictDerivAt (0 : ℝ) y).hasDerivAt
  have hexp : HasDerivAt (fun z => Real.exp (-(integralM M z)))
      (Real.exp (-(integralM M y)) * -(M y)) y := hF.neg.exp
  have hfun : psiPlus M = fun z => Real.exp (-(integralM M z)) := rfl
  rw [hfun, hexp.deriv]
  ring

theorem psiMinus_deriv {M : ℝ → ℝ} (hM : Continuous M) (y : ℝ) :
    deriv (psiMinus M) y = M y * psiMinus M y := by
  have hF : HasDerivAt (integralM M) (M y) y :=
    (hM.integral_hasStrictDerivAt (0 : ℝ) y).hasDerivAt
  have hexp : HasDerivAt (fun z => Real.exp (integralM M z))
      (Real.exp (integralM M y) * M y) y := hF.exp
  have hfun : psiMinus M = fun z => Real.exp (integralM M z) := rfl
  rw [hfun, hexp.deriv]
  ring

/-- `Q = ∂_y + M`. -/
def Qop (M : ℝ → ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ := deriv ψ y + M y * ψ y

/-- `Q† = −∂_y + M`. -/
def Qdag (M : ℝ → ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ := -deriv ψ y + M y * ψ y

/-- **Lema 4.2 (modo cero)**: `Q ψ_+ = 0`. -/
theorem psiPlus_zero {M : ℝ → ℝ} (hM : Continuous M) (y : ℝ) :
    Qop M (psiPlus M) y = 0 := by
  simp only [Qop, psiPlus_deriv hM y]
  ring

/-- **Lema 4.2 (modo cero)**: `Q† ψ_− = 0`. -/
theorem psiMinus_zero {M : ℝ → ℝ} (hM : Continuous M) (y : ℝ) :
    Qdag M (psiMinus M) y = 0 := by
  simp only [Qdag, psiMinus_deriv hM y]
  ring

/-! ## Lema 3.5: factorización BPS -/

/-- `U(φ) = ½ W'(φ)²`. -/
def Upot (W : ℝ → ℝ) : ℝ → ℝ := fun φ => (1 / 2 : ℝ) * (deriv W φ) ^ 2

/-- `W₂ = W''`. -/
def W2 (W : ℝ → ℝ) : ℝ → ℝ := deriv (deriv W)

/-- `W₃ = W'''`. -/
def W3 (W : ℝ → ℝ) : ℝ → ℝ := deriv (deriv (deriv W))

/-- Derivada de `U`: `U'(φ) = W'(φ)·W''(φ)`. -/
theorem hasDerivAt_Upot {W : ℝ → ℝ} (hW : ∀ φ, HasDerivAt (deriv W) (W2 W φ) φ) (φ : ℝ) :
    HasDerivAt (Upot W) (deriv W φ * W2 W φ) φ := by
  have h2 : HasDerivAt (fun z => (deriv W z) ^ 2) (2 * (deriv W φ) ^ (2 - 1) * W2 W φ) φ :=
    (hW φ).pow 2
  have h3 : HasDerivAt (Upot W) ((1 / 2 : ℝ) * (2 * (deriv W φ) ^ (2 - 1) * W2 W φ)) φ :=
    h2.const_mul (1 / 2 : ℝ)
  have hidx : (2 : ℕ) - 1 = 1 := rfl
  rw [hidx] at h3
  convert h3 using 1
  ring

/-- `U'' = (W'')² + W'·W'''`. -/
theorem Upot_dos {W : ℝ → ℝ} (hW : ∀ φ, HasDerivAt (deriv W) (W2 W φ) φ)
    (hW3 : ∀ φ, HasDerivAt (W2 W) (W3 W φ) φ) (φ : ℝ) :
    deriv (deriv (Upot W)) φ = (W2 W φ) ^ 2 + deriv W φ * W3 W φ := by
  have hfun : deriv (Upot W) = fun z => deriv W z * W2 W z := by
    funext z
    exact (hasDerivAt_Upot hW z).deriv
  rw [hfun]
  have hmul : HasDerivAt (fun z => deriv W z * W2 W z)
      (W2 W φ * W2 W φ + deriv W φ * W3 W φ) φ := (hW φ).mul (hW3 φ)
  rw [hmul.deriv]
  ring

/-- Operador normal `L_⊥ f = −f'' + U''(Φ)·f` (Definición 3.4). -/
def Lperp (W Φ f : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(deriv (deriv f) y) + deriv (deriv (Upot W)) (Φ y) * f y

/-- `Q(Q† f)` con `Q = ∂_y + W''(Φ_*)`, `Q† = −∂_y + W''(Φ_*)`. -/
def QQdag (W Φ f : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (Qdag (fun z => W2 W (Φ z)) f) y
    + W2 W (Φ y) * Qdag (fun z => W2 W (Φ z)) f y

/-- **Lema 3.5 (régimen BPS)**: si `Φ'_* = W'(Φ_*)` y `U = ½W'²`, entonces
`L_⊥ = Q Q†` como identidades de operadores sobre funciones dos veces diferenciables. -/
theorem bps_factorizacion {W Φ f : ℝ → ℝ}
    (hW : ∀ φ, HasDerivAt (deriv W) (W2 W φ) φ)
    (hW3 : ∀ φ, HasDerivAt (W2 W) (W3 W φ) φ)
    (hΦ : ∀ y, HasDerivAt Φ (deriv W (Φ y)) y)
    (hf : ∀ y, DifferentiableAt ℝ f y)
    (hf2 : ∀ y, DifferentiableAt ℝ (deriv f) y)
    (y : ℝ) :
    QQdag W Φ f y = Lperp W Φ f y := by
  have hv : HasDerivAt (fun z => W2 W (Φ z)) (W3 W (Φ y) * deriv W (Φ y)) y :=
    (hW3 (Φ y)).comp y (hΦ y)
  have h1 : HasDerivAt (fun z => -deriv f z) (-(deriv (deriv f) y)) y :=
    (hf2 y).hasDerivAt.neg
  have h2 : HasDerivAt (fun z => W2 W (Φ z) * f z)
      (W3 W (Φ y) * deriv W (Φ y) * f y + W2 W (Φ y) * deriv f y) y :=
    hv.mul (hf y).hasDerivAt
  have hQ : HasDerivAt (Qdag (fun z => W2 W (Φ z)) f)
      (-(deriv (deriv f) y)
        + (W3 W (Φ y) * deriv W (Φ y) * f y + W2 W (Φ y) * deriv f y)) y :=
    h1.add h2
  rw [QQdag, hQ.deriv, Lperp, Qdag, Upot_dos hW hW3 (Φ y)]
  ring

/-! ## Caso solitón: `M(y) = m·tanh y`, `ψ_+(y) = cosh(y)^{−m}` -/

/-- Perfil de masa del solitón BPS: `M(y) = m·tanh y`. -/
def Mtanh (m : ℝ) : ℝ → ℝ := fun y => m * Real.tanh y

/-- Modo quiral del solitón: `ψ_+(y) = cosh(y)^{−m}`. -/
def psiSoliton (m : ℝ) : ℝ → ℝ := fun y => (Real.cosh y) ^ (-m)

/-- El modo quiral del solitón resuelve `Q ψ = 0` (Lema 4.2 en forma cerrada). -/
theorem psiSoliton_deriv (m y : ℝ) :
    deriv (psiSoliton m) y = -(m * Real.tanh y) * psiSoliton m y := by
  have hfun : psiSoliton m = fun z => Real.exp (-m * Real.log (Real.cosh z)) := by
    funext z
    rw [psiSoliton, cosh_rpow_eq]
  have hlog := hasDerivAt_log_cosh y
  have h2 : HasDerivAt (fun z => -m * Real.log (Real.cosh z)) (-m * Real.tanh y) y :=
    hlog.const_mul (-m)
  have h3 : HasDerivAt (fun z => Real.exp (-m * Real.log (Real.cosh z)))
      (Real.exp (-m * Real.log (Real.cosh y)) * (-m * Real.tanh y)) y := h2.exp
  have hd : deriv (psiSoliton m) y
      = Real.exp (-m * Real.log (Real.cosh y)) * (-m * Real.tanh y) := by
    rw [hfun]
    exact h3.deriv
  have hval : psiSoliton m y = Real.exp (-m * Real.log (Real.cosh y)) := by
    simp only [psiSoliton]
    rw [cosh_rpow_eq]
  rw [hd, hval]
  ring

/-- **Lema 4.2 en el solitón**: `Q ψ_+ = 0` para `M = m·tanh`. -/
theorem psiSoliton_zero (m y : ℝ) :
    Qop (Mtanh m) (psiSoliton m) y = 0 := by
  have h := psiSoliton_deriv m y
  simp only [Qop, Mtanh, h]
  ring

/-- El perfil `Φ(y) = −tanh y` satisface la ecuación de Bogomolny `Φ' = W'(Φ)`
con `W'(φ) = φ² − 1` (pared de Bogomolny, cap. 3 §2). -/
theorem bogomolny_tanh (y : ℝ) :
    HasDerivAt (fun z => -Real.tanh z)
      ((fun φ : ℝ => φ ^ 2 - 1) (-Real.tanh y)) y := by
  have h1 : HasDerivAt (fun z => Real.tanh z) (1 - Real.tanh y ^ 2) y := hasDerivAt_tanh y
  have h2 : HasDerivAt (fun z => -Real.tanh z) (-(1 - Real.tanh y ^ 2)) y := h1.neg
  convert h2 using 1
  ring

/-! ## Cap. 5 §1: la parametrización softmax en `ℝ` -/

/-- Parametrización softmax de dos parámetros del interior del simplex:
`θ(q) = (e^{q¹}, e^{q²}, 1)/(e^{q¹}+e^{q²}+1)`. -/
def softmaxR (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp q.1 / (Real.exp q.1 + Real.exp q.2 + 1),
   Real.exp q.2 / (Real.exp q.1 + Real.exp q.2 + 1),
   1 / (Real.exp q.1 + Real.exp q.2 + 1))

/-- El denominador del softmax es estrictamente positivo. -/
theorem softmaxR_den_pos (q : ℝ × ℝ) :
    0 < Real.exp q.1 + Real.exp q.2 + 1 := by
  have h1 : 0 < Real.exp q.1 := Real.exp_pos _
  have h2 : 0 < Real.exp q.2 := Real.exp_pos _
  linarith

/-- `θ₁ + θ₂ + θ₃ = 1`. -/
theorem softmaxR_suma (q : ℝ × ℝ) :
    (softmaxR q).1 + (softmaxR q).2.1 + (softmaxR q).2.2 = 1 := by
  have hd : Real.exp q.1 + Real.exp q.2 + 1 ≠ 0 := ne_of_gt (softmaxR_den_pos q)
  simp only [softmaxR]
  field_simp

/-- Las tres componentes son estrictamente positivas: la imagen está en el
interior del simplex. -/
theorem softmaxR_pos (q : ℝ × ℝ) :
    0 < (softmaxR q).1 ∧ 0 < (softmaxR q).2.1 ∧ 0 < (softmaxR q).2.2 := by
  have hd := softmaxR_den_pos q
  refine ⟨?_, ?_, ?_⟩ <;> simp only [softmaxR] <;> positivity

/-- Razón `θ₁/θ₃ = e^{q¹}`: se recupera `q¹ = log(θ₁/θ₃)`. -/
theorem softmaxR_razon_primera (q : ℝ × ℝ) :
    (softmaxR q).1 / (softmaxR q).2.2 = Real.exp q.1 := by
  have hd : Real.exp q.1 + Real.exp q.2 + 1 ≠ 0 := ne_of_gt (softmaxR_den_pos q)
  have h3 : (softmaxR q).2.2 ≠ 0 := by
    have := softmaxR_pos q
    exact ne_of_gt this.2.2
  simp only [softmaxR]
  field_simp

theorem softmaxR_razon_segunda (q : ℝ × ℝ) :
    (softmaxR q).2.1 / (softmaxR q).2.2 = Real.exp q.2 := by
  have hd : Real.exp q.1 + Real.exp q.2 + 1 ≠ 0 := ne_of_gt (softmaxR_den_pos q)
  have h3 : (softmaxR q).2.2 ≠ 0 := by
    have := softmaxR_pos q
    exact ne_of_gt this.2.2
  simp only [softmaxR]
  field_simp

/-- La parametrización softmax es inyectiva en `(q¹, q²)` (identificabilidad de
los parámetros del simplex). -/
theorem softmaxR_inyectiva (q q' : ℝ × ℝ) (h : softmaxR q = softmaxR q') : q = q' := by
  have h1 : Real.exp q.1 = Real.exp q'.1 := by
    rw [← softmaxR_razon_primera q, ← softmaxR_razon_primera q', h]
  have h2 : Real.exp q.2 = Real.exp q'.2 := by
    rw [← softmaxR_razon_segunda q, ← softmaxR_razon_segunda q', h]
  have hq1 : q.1 = q'.1 := Real.exp_injective h1
  have hq2 : q.2 = q'.2 := Real.exp_injective h2
  exact Prod.ext hq1 hq2

end Riveros.Fisica.Analitico
