import Init
import Riveros.FisicaSelector

/-!
# Fisica Riveriana II — potencial térmico, bifurcación de masa y disipación

Fuente: O. Riveros, *Fisica Riveriana: tratado extremo expandido*,
docs/important/fisica-riveriana/Fisica-Riveriana.tex

- cap. 5 §2 (Definición 5.6, energía de fases reducida; Teorema 5.7, disipación
  cosmológica con fuente térmica externa),
- cap. 5 §3 (submodelo mínimo `ℤ₂`-par de Landau–Yukawa, Proposición 5.10:
  bifurcación térmica interfacial; Corolario 5.13: ley crítica de masa),
- cap. 10 §2 (Teorema 10.5: nulo estructural, masa nula por encima de `T_c`).

Resultados:

- `landauD_factor`: `∂_χ V_eff = χ·(α(T − T_c) + βχ²)` para el submodelo mínimo
  `V_eff = ½α(T − T_c)χ² + ¼βχ⁴` (Proposición 5.10).
- `bifurcacion_sobre_critico` (Proposición 5.10 (i)): con `α, β > 0` y `T_c < T`,
  el único punto crítico es `χ = 0`.
- `bifurcacion_estable_arriba`: en ese régimen `∂²_χ V_eff(χ = 0) = α(T − T_c) > 0`
  (mínimo: la rama `χ = 0` es estable).
- `bifurcacion_bajo_critico` y `bifurcacion_bajo_critico_converse`
  (Proposición 5.10 (iii)): con `T < T_c`, los puntos críticos no nulos son
  exactamente las dos ramas `χ² = α(T_c − T)/β` (`χ_±`), y sólo ellos.
- `ramas_estables_abajo`: `∂²_χ V_eff = 2α(T_c − T) > 0` sobre las ramas no
  nulas, i.e. `χ_±` son estables.
- `masa_critica_cuadrada` (Corolario 5.13, en forma cuadrática sin raíz):
  `m_f = y_f χ` con `χ² = α(T_c − T)/β` ⟹ `m_f² = y_f²·α(T_c − T)/β`.
- `masa_nula_arriba` (Teorema 10.5, nulo estructural (ii)): con `α, β > 0` y
  `T_c < T`, todo punto crítico satisface `m_f² = 0`.
- `disipacion_cosmologica` (Teorema 5.7): con la ecuación de minisuperspacio
  `G·f·(q̈ + 3Hq̇) + ∂_q V = 0` se tiene
  `dE_Θ/dt = −3H·f·G·q̇² + ∂_T V·Ṫ`.
- `energia_no_creciente`: si `H ≥ 0`, `Ṫ ≤ 0`, `∂_T V ≥ 0`, `f ≥ 0`, `G ≥ 0`,
  entonces `dE_Θ/dt ≤ 0`.

Lo que **no** se formaliza aquí (y no se reclama): la existencia de la rama
`χ_*`, la derivada como límite, el «forcing lento» del Teorema 5.15 (seguimiento
adiabático, que es análisis de EDOs con cotas en norma covariante) y la
integración funcional del sector pesado (Proposición 5.9), que es teoría de
campos. Se formaliza la capa algebraica exacta: factorizaciones, signos,
estabilidad cuadrática y la identidad de disipación.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib) para los enunciados
escritos; [MODELO] para su lectura como resultados del tratado.
-/

namespace Riveros.Fisica

/-! ## Potencial de Landau `ℤ₂`-par (cap. 5 §3) -/

/-- Potencial acoplado del submodelo mínimo `ℤ₂`-par:
`V_eff = ½α(T − T_c)χ² + ¼βχ⁴` (el término `U₀ + γ` se omite por ser constante
en `χ`). -/
def landau (a b T Tc chi : Rat) : Rat :=
  (1 / 2) * a * (T - Tc) * (chi * chi) + (1 / 4) * b * ((chi * chi) * (chi * chi))

/-- `∂_χ V_eff = α(T − T_c)χ + βχ³`. -/
def landauD (a b T Tc chi : Rat) : Rat := a * (T - Tc) * chi + b * (chi * (chi * chi))

/-- `∂²_χ V_eff = α(T − T_c) + 3βχ²`. -/
def landauD2 (a b T Tc chi : Rat) : Rat := a * (T - Tc) + 3 * b * (chi * chi)

/-- Factorización del gradiente: `∂_χ V_eff = χ(α(T − T_c) + βχ²)`. -/
theorem landauD_factor (a b T Tc chi : Rat) :
    landauD a b T Tc chi = chi * (a * (T - Tc) + b * (chi * chi)) := by
  unfold landauD
  grind

/-- El corchete `α(T − T_c) + βχ²` es estrictamente positivo si `α, β > 0`,
  `T_c < T`. -/
theorem corchete_positivo (a b T Tc chi : Rat) (ha : 0 < a) (hb : 0 < b) (hT : Tc < T) :
    0 < a * (T - Tc) + b * (chi * chi) := by
  have h1 : 0 < a * (T - Tc) := by
    have : 0 < T - Tc := by grind
    exact Rat.mul_pos ha this
  have h2 : 0 ≤ b * (chi * chi) :=
    Rat.mul_nonneg (Rat.le_of_lt hb) (sq_nonneg chi)
  have hsum : 0 ≤ a * (T - Tc) + b * (chi * chi) := Rat.add_nonneg (Rat.le_of_lt h1) h2
  have hne : a * (T - Tc) + b * (chi * chi) ≠ 0 := by
    intro h
    grind
  exact (Rat.lt_iff_le_and_ne).mpr ⟨hsum, Ne.symm hne⟩

/-! ## Proposición 5.10: bifurcación térmica interfacial -/

/-- **Proposición 5.10 (i)**: si `T > T_c(Θ)` con `α, β > 0`, el único punto
crítico del potencial mínimo es `χ = 0`. -/
theorem bifurcacion_sobre_critico (a b T Tc chi : Rat)
    (ha : 0 < a) (hb : 0 < b) (hT : Tc < T) (hcrit : landauD a b T Tc chi = 0) :
    chi = 0 := by
  rw [landauD_factor] at hcrit
  rcases Rat.mul_eq_zero.mp hcrit with h | h
  · exact h
  · exact absurd h (Ne.symm (Rat.ne_of_lt (corchete_positivo a b T Tc chi ha hb hT)))

/-- **Proposición 5.10 (i), estabilidad**: en el régimen `T > T_c` la rama
`χ = 0` es un mínimo estricto: `∂²_χ V_eff = α(T − T_c) > 0`. -/
theorem bifurcacion_estable_arriba (a b T Tc : Rat)
    (ha : 0 < a) (_hb : 0 < b) (hT : Tc < T) :
    0 < landauD2 a b T Tc 0 := by
  unfold landauD2
  have : 0 < T - Tc := by grind
  have h := Rat.mul_pos ha this
  grind

/-- **Proposición 5.10 (iii), ida**: con `T < T_c` y `α, β > 0`, todo `χ` con
`χ² = α(T_c − T)/β` es punto crítico. (Las dos raíces `χ_± = ±√(α(T_c−T)/β)`
son las ramas `ℤ₂`-simétricas.) -/
theorem bifurcacion_bajo_critico (a b T Tc chi : Rat)
    (_ha : 0 < a) (hb : 0 < b) (_hT : T < Tc)
    (hchi : chi * chi = a * (Tc - T) / b) :
    landauD a b T Tc chi = 0 := by
  have hbne : b ≠ 0 := Ne.symm (Rat.ne_of_lt hb)
  have hmul : b * (chi * chi) = a * (Tc - T) := by
    rw [hchi]
    have h := Rat.div_mul_cancel (a := a * (Tc - T)) (b := b) hbne
    grind
  rw [landauD_factor]
  have hbr : a * (T - Tc) + b * (chi * chi) = 0 := by grind
  rw [hbr]
  grind

/-- **Proposición 5.10 (iii), vuelta**: con `T < T_c`, todo punto crítico no nulo
verifica `χ² = α(T_c − T)/β`; no hay otras ramas. -/
theorem bifurcacion_bajo_critico_converse (a b T Tc chi : Rat)
    (_ha : 0 < a) (hb : 0 < b)
    (hcrit : landauD a b T Tc chi = 0) (hchi : chi ≠ 0) :
    chi * chi = a * (Tc - T) / b := by
  have hbne : b ≠ 0 := Ne.symm (Rat.ne_of_lt hb)
  rw [landauD_factor] at hcrit
  rcases Rat.mul_eq_zero.mp hcrit with h | h
  · exact absurd h hchi
  · have hmul : b * (chi * chi) = a * (Tc - T) := by grind
    have hinv : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hbne
    rw [Rat.div_def]
    grind

/-- **Proposición 5.10 (iii), estabilidad**: sobre las ramas no nulas,
`∂²_χ V_eff = 2α(T_c − T) > 0`, de modo que `χ_±` son estables. -/
theorem ramas_estables_abajo (a b T Tc chi : Rat)
    (ha : 0 < a) (hb : 0 < b) (_hT : T < Tc)
    (hchi : chi * chi = a * (Tc - T) / b) :
    landauD2 a b T Tc chi = 2 * a * (Tc - T) ∧ 0 < landauD2 a b T Tc chi := by
  have hbne : b ≠ 0 := Ne.symm (Rat.ne_of_lt hb)
  have hmul : b * (chi * chi) = a * (Tc - T) := by
    rw [hchi]
    have h := Rat.div_mul_cancel (a := a * (Tc - T)) (b := b) hbne
    grind
  have hval : landauD2 a b T Tc chi = 2 * a * (Tc - T) := by
    unfold landauD2
    grind
  refine ⟨hval, ?_⟩
  rw [hval]
  have h1 : 0 < a * (Tc - T) := by
    have : 0 < Tc - T := by grind
    exact Rat.mul_pos ha this
  grind

/-! ## Corolario 5.13: ley crítica de masa (forma cuadrática) -/

/-- **Corolario 5.13**, sin raíz: si el fermión acopla por Yukawa sólo a `χ`
(`m_f = y_f χ`), entonces sobre la rama crítica
`m_f² = y_f²·α(T_c − T)/β`. -/
theorem masa_critica_cuadrada (a b T Tc chi y : Rat)
    (hchi : chi * chi = a * (Tc - T) / b) :
    (y * chi) * (y * chi) = (y * y) * (a * (Tc - T) / b) := by
  rw [← hchi]
  grind

/-- **Teorema 10.5 (nulo estructural (ii))**: por encima de `T_c` la masa
fermiónica se anula en el submodelo mínimo. -/
theorem masa_nula_arriba (a b T Tc chi y : Rat)
    (ha : 0 < a) (hb : 0 < b) (hT : Tc < T)
    (hcrit : landauD a b T Tc chi = 0) :
    (y * chi) * (y * chi) = 0 := by
  have h0 : chi = 0 := bifurcacion_sobre_critico a b T Tc chi ha hb hT hcrit
  rw [h0]
  grind

/-! ## Definición 5.6 y Teorema 5.7: energía de fases y disipación -/

/-- Energía de fases reducida `E_Θ = ½ f_Θ² G q̇² + V^eff` (Definición 5.6), en
el caso unidimensional de la fórmula del Teorema 5.7. -/
def energiaFases (f G qd V : Rat) : Rat := (1 / 2) * f * G * (qd * qd) + V

/-- **Teorema 5.7 (disipación cosmológica)**: con la ecuación covariante de
minisuperspacio `G·f·(q̈ + 3Hq̇) + ∂_q V = 0` y `∂_T V` la dependencia térmica
explícita,
`dE_Θ/dt = f G q̇ q̈ + ∂_q V·q̇ + ∂_T V·Ṫ = −3H·f·G·q̇² + ∂_T V·Ṫ`. -/
theorem disipacion_cosmologica (f G qd qdd H Vq VT Td : Rat)
    (h : G * (f * (qdd + 3 * H * qd)) + Vq = 0) :
    f * G * qd * qdd + Vq * qd + VT * Td
      = -(3 * H) * (f * G * (qd * qd)) + VT * Td := by
  grind

/-- **Teorema 5.7, caso no creciente**: con `H ≥ 0`, `Ṫ ≤ 0`, `∂_T V ≥ 0`,
`f ≥ 0` y `G ≥ 0`, la energía reducida no crece. -/
theorem energia_no_creciente (f G qd qdd H Vq VT Td : Rat)
    (hH : 0 ≤ H) (hTd : Td ≤ 0) (hVT : 0 ≤ VT) (hf : 0 ≤ f) (hG : 0 ≤ G)
    (h : G * (f * (qdd + 3 * H * qd)) + Vq = 0) :
    f * G * qd * qdd + Vq * qd + VT * Td ≤ 0 := by
  rw [disipacion_cosmologica f G qd qdd H Vq VT Td h]
  have h1 : 0 ≤ 3 * H := by grind
  have h2 : 0 ≤ f * G := Rat.mul_nonneg hf hG
  have h3 : 0 ≤ qd * qd := sq_nonneg qd
  have h23 : 0 ≤ f * G * (qd * qd) := Rat.mul_nonneg h2 h3
  have h4 : 0 ≤ (3 * H) * (f * G * (qd * qd)) := Rat.mul_nonneg h1 h23
  have h5 : VT * Td ≤ 0 := by
    have : 0 ≤ -Td := by grind
    have h6 : 0 ≤ VT * (-Td) := Rat.mul_nonneg hVT this
    grind
  grind

/-- La energía reducida es no negativa si lo son el término cinético y el
potencial efectivo. -/
theorem energia_no_negativa (f G qd V : Rat) (hf : 0 ≤ f) (hG : 0 ≤ G) (hV : 0 ≤ V) :
    0 ≤ energiaFases f G qd V := by
  unfold energiaFases
  have h1 : 0 ≤ (1 / 2 : Rat) := by grind
  have h2 : 0 ≤ f * G := Rat.mul_nonneg hf hG
  have h3 : 0 ≤ qd * qd := sq_nonneg qd
  have h12 : 0 ≤ (1 / 2) * (f * G) := Rat.mul_nonneg h1 h2
  have h123 : 0 ≤ (1 / 2) * (f * G) * (qd * qd) := Rat.mul_nonneg h12 h3
  grind

end Riveros.Fisica
