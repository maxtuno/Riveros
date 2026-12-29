import Init

/-!
# Fisica Riveriana I — selector simplecial, salto de interfaz y conteo de potencias

Fuente: O. Riveros, *Fisica Riveriana: tratado extremo expandido*,
docs/important/fisica-riveriana/Fisica-Riveriana.tex

- cap. 2 §1 (salto interfacial `[X] = X₊ − X₋`, normal `n`, curvatura extrínseca),
- cap. 3 §1 (`ds² = h_ij dx^i dx^j + σ dy²`, `σ = ±1`),
- cap. 5 §1 (Definición 5.2 y Lema 5.3: parametrización del interior del simplex
  y positividad de la métrica simplecial inducida),
- cap. 6 §1 y apéndice G (Definición 6.4 y Definición G.1: conteo de potencias).

Resultados:

- `salto_consigo`, `salto_swap`, `salto_add`, `salto_mul`: el salto `[X] := X₊ − X₋`
  se anula en la costura, cambia de signo al intercambiar lados y es lineal.
- `sigmaNormal_cuadra`: `σ² = 1`, con `σ = +1` espacial y `σ = −1` temporal.
- `simplex_suma`, `simplex_pos_*`: con pesos positivos `a, b, c` la parametrización
  `(θ₁, θ₂, θ₃) = (a, b, c)/(a+b+c)` satisface `θ₁+θ₂+θ₃ = 1` y `θᵢ > 0`.
- `simplex_razon_*`, `simplex_inyectiva`: con `c = 1` (forma `a = e^{q¹}`,
  `b = e^{q²}`, `c = 1` de la softmax) se recupera `a = θ₁/θ₃`, `b = θ₂/θ₃` y la
  parametrización es inyectiva en `(a, b)`.
- `detG_simplecial`, `detG_positivo`, `forma_cuadratica_positiva`: para `Ĝ = δ`
  la métrica inducida `G_ij = δ_ij θᵢ − θᵢθⱼ` (`i, j ∈ {1, 2}`) tiene
  `det G = θ₁θ₂θ₃ > 0` y forma cuadrática definida positiva (Lema 5.3 en el
  caso mínimo).
- `dim_*`: conteo de potencias de la Definición 6.4 / G.1 y sus especializaciones
  `d = 4`, más la relación entre estratos `[Ψ]_bulk = [ψ_Σ]_Σ + 1/2`.

Lo que **no** se formaliza aquí (y no se reclama): la exponencial del mapa
softmax (no hay `ℝ` en el núcleo de Lean sin Mathlib: se formaliza su parte
algebraica con `a, b, c > 0` arbitrarios) ni la geometría de la curvatura
extrínseca del Teorema 2.5, que es analítica.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib) para los enunciados
escritos; [MODELO] para su lectura como resultados del tratado.
-/

namespace Riveros.Fisica

/-! ## Auxiliares de orden en `ℚ` -/

/-- El cuadrado de un racional es no negativo. -/
theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have h2 : 0 ≤ (-x) * (-x) := Rat.mul_nonneg h' h'
    grind

/-- El cuadrado de un racional no nulo es estrictamente positivo. -/
theorem sq_pos_of_ne {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  have hnn : 0 ≤ x * x := sq_nonneg x
  have hne : x * x ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · exact hx h1
    · exact hx h1
  exact (Rat.lt_iff_le_and_ne).mpr ⟨hnn, Ne.symm hne⟩

/-- De `0 < a` y `a·b > 0` se sigue `0 < b`. -/
theorem pos_of_mul_pos_left {a b : Rat} (ha : 0 < a) (h : 0 < a * b) : 0 < b := by
  rcases Rat.le_total (a := 0) (b := b) with hb | hb
  · refine (Rat.lt_iff_le_and_ne).mpr ⟨hb, Ne.symm ?_⟩
    intro hb0
    rw [hb0] at h
    have hz : a * 0 = 0 := by grind
    rw [hz] at h
    exact absurd h Rat.lt_irrefl
  · have hnb : 0 ≤ -b := by grind
    have h2 : 0 ≤ a * (-b) := Rat.mul_nonneg (Rat.le_of_lt ha) hnb
    grind

/-- Un producto de un positivo por un no nulo no es nulo. -/
theorem mul_ne_zero_of_pos {a x : Rat} (ha : 0 < a) (hx : x ≠ 0) : a * x ≠ 0 := by
  intro h
  rcases Rat.mul_eq_zero.mp h with h1 | h1
  · exact (Ne.symm (Rat.ne_of_lt ha)) h1
  · exact hx h1

/-! ## Salto interfacial y orientación normal (cap. 2 y cap. 3) -/

/-- Salto de una magnitud con dos trazas sobre la costura:
`[X] := X₊|_Σ − X₋|_Σ` (convención de (2.14)–(2.17)). -/
def salto (xp xm : Rat) : Rat := xp - xm

/-- El salto se anula cuando ambas trazas coinciden. -/
theorem salto_consigo (x : Rat) : salto x x = 0 := by
  unfold salto; grind

/-- Intercambiar los lados cambia el signo del salto. -/
theorem salto_swap (xp xm : Rat) : salto xm xp = -salto xp xm := by
  unfold salto; grind

/-- El salto es aditivo. -/
theorem salto_add (xp xm yp ym : Rat) :
    salto (xp + yp) (xm + ym) = salto xp xm + salto yp ym := by
  unfold salto; grind

/-- El salto es homogéneo. -/
theorem salto_mul (k xp xm : Rat) : salto (k * xp) (k * xm) = k * salto xp xm := by
  unfold salto; grind

/-- Signo `σ = ±1` de la dirección normal en `ds² = h_ij dx^i dx^j + σ dy²`
(cap. 3 §1; `true` = dirección espacial, `false` = temporal). -/
def sigmaNormal (espacial : Bool) : Rat := if espacial then 1 else -1

/-- `(-1)·(-1) = 1` en `ℚ`. -/
theorem neg_one_mul_neg_one : (-1 : Rat) * (-1) = 1 := by grind

/-- `σ² = 1` para ambas elecciones. -/
theorem sigmaNormal_cuadra (b : Bool) : sigmaNormal b * sigmaNormal b = 1 := by
  cases b <;> simp [sigmaNormal, neg_one_mul_neg_one]

theorem sigmaNormal_espacial : sigmaNormal true = 1 := by simp [sigmaNormal]

theorem sigmaNormal_temporal : sigmaNormal false = -1 := by simp [sigmaNormal]

/-! ## Selector simplecial (cap. 5 §1) -/

/-- Interior del simplex con pesos positivos: `θ = a/(a+b+c)`, etc.
Con `a = e^{q¹}`, `b = e^{q²}`, `c = 1` es la parametrización softmax de (5.1);
se formaliza la parte algebraica, sin exponencial. -/
def simplex (a b c : Rat) : Rat × Rat × Rat :=
  (a / (a + b + c), b / (a + b + c), c / (a + b + c))

/-- La parametrización satisface la restricción afín `Σᵢ θᵢ = 1`. -/
theorem simplex_suma (a b c : Rat) (h : a + b + c ≠ 0) :
    (simplex a b c).1 + (simplex a b c).2.1 + (simplex a b c).2.2 = 1 := by
  unfold simplex
  simp only
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  grind

/-- La parametrización es estrictamente positiva en el interior. -/
theorem simplex_pos_primera (a b c : Rat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (simplex a b c).1 := by
  unfold simplex
  simp only
  have hs : 0 < a + b + c := by grind
  have hinv : 0 < (a + b + c)⁻¹ := Rat.inv_pos.mpr hs
  rw [Rat.div_def]
  exact Rat.mul_pos ha hinv

theorem simplex_pos_segunda (a b c : Rat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (simplex a b c).2.1 := by
  unfold simplex
  simp only
  have hs : 0 < a + b + c := by grind
  have hinv : 0 < (a + b + c)⁻¹ := Rat.inv_pos.mpr hs
  rw [Rat.div_def]
  exact Rat.mul_pos hb hinv

theorem simplex_pos_tercera (a b c : Rat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (simplex a b c).2.2 := by
  unfold simplex
  simp only
  have hs : 0 < a + b + c := by grind
  have hinv : 0 < (a + b + c)⁻¹ := Rat.inv_pos.mpr hs
  rw [Rat.div_def]
  exact Rat.mul_pos hc hinv

/-- Con `c = 1` la parametrización recupera los pesos: `θ₁/θ₃ = a`. Ésta es la
lectura `q¹ = log a`, `q² = log b` de la softmax. -/
theorem simplex_razon_primera (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    (simplex a b 1).1 / (simplex a b 1).2.2 = a := by
  unfold simplex
  simp only
  have hs : a + b + 1 ≠ 0 := by grind
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  grind

theorem simplex_razon_segunda (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    (simplex a b 1).2.1 / (simplex a b 1).2.2 = b := by
  unfold simplex
  simp only
  have hs : a + b + 1 ≠ 0 := by grind
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  grind

/-- Con `c = 1` la parametrización es inyectiva en `(a, b)`. -/
theorem simplex_inyectiva (a b a' b' : Rat)
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (h1 : (simplex a b 1).1 = (simplex a' b' 1).1)
    (h2 : (simplex a b 1).2.1 = (simplex a' b' 1).2.1)
    (h3 : (simplex a b 1).2.2 = (simplex a' b' 1).2.2) :
    a = a' ∧ b = b' := by
  have r1 : (simplex a b 1).1 / (simplex a b 1).2.2 = a := simplex_razon_primera a b ha hb
  have r1' : (simplex a' b' 1).1 / (simplex a' b' 1).2.2 = a' :=
    simplex_razon_primera a' b' ha' hb'
  have r2 : (simplex a b 1).2.1 / (simplex a b 1).2.2 = b := simplex_razon_segunda a b ha hb
  have r2' : (simplex a' b' 1).2.1 / (simplex a' b' 1).2.2 = b' :=
    simplex_razon_segunda a' b' ha' hb'
  constructor
  · calc a = (simplex a b 1).1 / (simplex a b 1).2.2 := r1.symm
      _ = (simplex a' b' 1).1 / (simplex a' b' 1).2.2 := by rw [h1, h3]
      _ = a' := r1'
  · calc b = (simplex a b 1).2.1 / (simplex a b 1).2.2 := r2.symm
      _ = (simplex a' b' 1).2.1 / (simplex a' b' 1).2.2 := by rw [h2, h3]
      _ = b' := r2'

/-! ## Métrica simplecial inducida (Definición 5.2 y Lema 5.3) -/

/-- Componente `G_11 = θ₁ − θ₁²` de la métrica inducida en el caso mínimo `Ĝ = δ`. -/
def g11 (t1 : Rat) : Rat := t1 - t1 * t1

/-- Componente `G_12 = −θ₁θ₂`. -/
def g12 (t1 t2 : Rat) : Rat := -(t1 * t2)

/-- Componente `G_22 = θ₂ − θ₂²`. -/
def g22 (t2 : Rat) : Rat := t2 - t2 * t2

/-- Determinante de la métrica inducida: `det G = θ₁ θ₂ θ₃`, con `θ₃ = 1 − θ₁ − θ₂`.
Éste es el contenido exacto del Lema 5.3 en el caso mínimo `Ĝ = δ`
(`G = Jᵀ Ĝ J` con `J` de rango 2 sobre el interior). -/
theorem detG_simplecial (t1 t2 : Rat) :
    g11 t1 * g22 t2 - g12 t1 t2 * g12 t1 t2 = t1 * t2 * (1 - t1 - t2) := by
  unfold g11 g12 g22
  grind

/-- Positividad estricta del determinante en el interior: `θ₁, θ₂, θ₃ > 0` ⟹ `det G > 0`. -/
theorem detG_positivo (t1 t2 : Rat) (h1 : 0 < t1) (h2 : 0 < t2)
    (h3 : 0 < 1 - t1 - t2) :
    0 < g11 t1 * g22 t2 - g12 t1 t2 * g12 t1 t2 := by
  rw [detG_simplecial]
  exact Rat.mul_pos (Rat.mul_pos h1 h2) h3

/-- `G_11 > 0` en el interior. -/
theorem g11_positivo (t1 t2 : Rat) (h1 : 0 < t1) (h2 : 0 < t2)
    (h3 : 0 < 1 - t1 - t2) :
    0 < g11 t1 := by
  unfold g11
  have : 0 < 1 - t1 := by grind
  have h := Rat.mul_pos h1 this
  grind

/-- Identidad que exhibe la definición positiva de una forma `2×2`:
`a·(a x² + 2 b x y + c y²) = (a x + b y)² + (a c − b²) y²`. -/
theorem cuad_ident (a b c x y : Rat) :
    a * (a * (x * x) + 2 * b * x * y + c * (y * y))
      = (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
  grind

/-- Identidad que exhibe la definición positiva para `2×2`:
`G_11·(G_11 x² + 2 G_12 x y + G_22 y²) = (G_11 x + G_12 y)² + (det G) y²`. -/
theorem forma_cuadratica_identidad (t1 t2 x y : Rat) :
    g11 t1 * (g11 t1 * (x * x) + 2 * g12 t1 t2 * x * y + g22 t2 * (y * y))
      = (g11 t1 * x + g12 t1 t2 * y) * (g11 t1 * x + g12 t1 t2 * y)
        + (g11 t1 * g22 t2 - g12 t1 t2 * g12 t1 t2) * (y * y) :=
  cuad_ident (g11 t1) (g12 t1 t2) (g22 t2) x y

/-- **Lema 5.3 (caso mínimo `Ĝ = δ`)**: en el interior del simplex la forma
cuadrática de la métrica inducida es definida positiva. -/
theorem forma_cuadratica_positiva (t1 t2 x y : Rat)
    (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < 1 - t1 - t2)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < g11 t1 * (x * x) + 2 * g12 t1 t2 * x * y + g22 t2 * (y * y) := by
  have hg11 : 0 < g11 t1 := g11_positivo t1 t2 h1 h2 h3
  have hdet : 0 < g11 t1 * g22 t2 - g12 t1 t2 * g12 t1 t2 := detG_positivo t1 t2 h1 h2 h3
  have hbig : 0 < g11 t1 * (g11 t1 * (x * x) + 2 * g12 t1 t2 * x * y + g22 t2 * (y * y)) := by
    rw [forma_cuadratica_identidad]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        rcases hxy with h | h
        · exact h
        · exact absurd hy h
      have hxy0 : g11 t1 * x + g12 t1 t2 * y = g11 t1 * x := by rw [hy]; grind
      have hy0 : (g11 t1 * g22 t2 - g12 t1 t2 * g12 t1 t2) * (y * y) = 0 := by rw [hy]; grind
      rw [hxy0, hy0]
      have hsq : 0 < (g11 t1 * x) * (g11 t1 * x) :=
        sq_pos_of_ne (mul_ne_zero_of_pos hg11 hx)
      grind
    · have hpos : 0 < (g11 t1 * g22 t2 - g12 t1 t2 * g12 t1 t2) * (y * y) :=
        Rat.mul_pos hdet (sq_pos_of_ne hy)
      have hnn := sq_nonneg (g11 t1 * x + g12 t1 t2 * y)
      grind
  exact pos_of_mul_pos_left hg11 hbig

/-- La traza de la métrica inducida es positiva en el interior. -/
theorem trazaG_positiva (t1 t2 : Rat) (h1 : 0 < t1) (h2 : 0 < t2)
    (h3 : 0 < 1 - t1 - t2) :
    0 < g11 t1 + g22 t2 := by
  have ha := g11_positivo t1 t2 h1 h2 h3
  have hb : 0 < g22 t2 := by
    unfold g22
    have : 0 < 1 - t2 := by grind
    have h := Rat.mul_pos h2 this
    grind
  have hnn : 0 ≤ g11 t1 + g22 t2 :=
    Rat.add_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt hb)
  have hne : g11 t1 + g22 t2 ≠ 0 := by
    intro h
    grind
  exact (Rat.lt_iff_le_and_ne).mpr ⟨hnn, Ne.symm hne⟩

/-! ## Conteo de potencias (Definición 6.4 y Definición G.1) -/

/-- `[φ]_bulk = (d − 1)/2`. -/
def dimPhiBulk (d : Rat) : Rat := (d - 1) / 2

/-- `[A_μ]_bulk = (d − 1)/2`. -/
def dimA_muBulk (d : Rat) : Rat := (d - 1) / 2

/-- `[Ψ]_bulk = d/2`. -/
def dimPsiBulk (d : Rat) : Rat := d / 2

/-- `[ψ_Σ]_Σ = (d − 1)/2`. -/
def dimPsiSigma (d : Rat) : Rat := (d - 1) / 2

/-- `[A_i]_Σ = (d − 2)/2`. -/
def dimAiSigma (d : Rat) : Rat := (d - 2) / 2

/-- `[H]_Σ = (d − 2)/2`. -/
def dimHSigma (d : Rat) : Rat := (d - 2) / 2

/-- `D_bulk = d + 1`. -/
def Dbulk (d : Rat) : Rat := d + 1

/-- `D_Σ = d`. -/
def DSigma (d : Rat) : Rat := d

/-- Las dos capas coinciden: `[φ]_bulk = [A_μ]_bulk`. -/
theorem dimPhi_eq_A_mu (d : Rat) : dimPhiBulk d = dimA_muBulk d := rfl

/-- La capa interfacial coincide: `[A_i]_Σ = [H]_Σ`. -/
theorem dimAi_eq_H (d : Rat) : dimAiSigma d = dimHSigma d := rfl

/-- Relación entre estratos: `[Ψ]_bulk = [ψ_Σ]_Σ + 1/2`. -/
theorem dimPsiBulk_eq (d : Rat) : dimPsiBulk d = dimPsiSigma d + 1 / 2 := by
  unfold dimPsiBulk dimPsiSigma; grind

/-- El campo `H` es marginal en la interfaz: `[H]_Σ = 1 = D_Σ − 3` con `d = 4`
(`H` tiene dimensión uno en cuatro dimensiones interfaciales). -/
theorem dimH_d4 : dimHSigma 4 = 1 := by unfold dimHSigma; grind

/-- Especialización `d = 4`: `[A_i]_Σ = 1`. -/
theorem dimAi_d4 : dimAiSigma 4 = 1 := by unfold dimAiSigma; grind

/-- Especialización `d = 4`: `[ψ_Σ]_Σ = 3/2`. -/
theorem dimPsi_d4 : dimPsiSigma 4 = 3 / 2 := by unfold dimPsiSigma; grind

/-- Especialización `d = 4`: `[Ψ]_bulk = d/2 = 2`. -/
theorem dimPsiBulk_d4 : dimPsiBulk 4 = 2 := by unfold dimPsiBulk; grind

/-- Especialización `d = 4`: `[φ]_bulk = 3/2`, igual que `[ψ_Σ]_Σ`. -/
theorem dimPhi_d4 : dimPhiBulk 4 = 3 / 2 := by unfold dimPhiBulk; grind

/-- Especialización fenomenológica: `D_Σ = 4` y `D_bulk = 5`. -/
theorem D_d4 : DSigma 4 = 4 ∧ Dbulk 4 = 5 := by
  constructor
  · unfold DSigma; grind
  · unfold Dbulk; grind

/-- Un operador interfacial de dimensión `n` es irrelevante exactamente cuando el
exponente de su coeficiente de Wilson es positivo: `n > D_Σ ↔ 0 < n − D_Σ`. -/
theorem exponente_wilson (n D : Rat) : (n > D → 0 < n - D) ∧ (n - D > 0 → n > D) := by
  constructor <;> intro h <;> grind

/-- El exponente del bulk es `n − D_bulk = n − d − 1`. -/
theorem exponente_bulk (n d : Rat) : n - Dbulk d = n - d - 1 := by unfold Dbulk; grind

end Riveros.Fisica
