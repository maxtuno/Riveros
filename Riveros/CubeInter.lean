import Riveros.Dsop

/-!
# Intersección de subcubos y contribución por término (Prop. 4.2)

Fuente: O. Riveros, *COVERTRACE-SAT: compilación por subcubos disjuntos*, Parte I,
§4.1 (Prop. 4.2): «cada cubo `u ∈ U` contribuye `2^{n−k(u)−t}` a `c(ρ)`, donde `t` es el
número de coordenadas fijadas por `ρ` y libres en `u`, siempre que `u` concuerde con `ρ`
en sus coordenadas fijadas, y 0 en otro caso».

Decisión [METAFORMAL] de la ronda 8: no se formaliza un modelo de coste con bitmasks
(sería específico de una representación y no reutilizable). En su lugar se formaliza la
identidad aritmética exacta que sostiene el argumento, que sí es reutilizable:

  `satCount n (fun a => inCube u a && inCube ρ a)`
      `= if compatible u ρ then 2 ^ (freeCount n u − diffCount n u ρ) else 0`

Contenido:

- `interPat`: intersección de dos patrones (meet del retículo de patrones).
- **`inCube_interPat`**: con `compatible p r`, `Q(interPat p r) = Q(p) ∩ Q(r)`.
- **`satCount_inter`**: `|Q(p) ∩ Q(r)| = if compatible then 2^{freeCount (interPat)} else 0`.
- **`freeCount_eq_inter_add_diffCount`**: `freeCount (interPat u ρ) + diffCount n u ρ
  = freeCount u` (i.e. `(n − k(u) − t) + t = n − k(u)`).
- **`covCount_term`**: contribución por término de Prop. 4.2.
- **`covCount_sum_inter`**: `c(ρ)` como suma de las `|U|` contribuciones por término.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.SAT

/-! ## Intersección de patrones -/

/-- Intersección de dos patrones: en cada coordenada toma el valor fijado por `p` si lo
hay, y si no el de `r`. Es el meet del retículo de patrones. -/
def interPat {n : Nat} (p r : Pat n) : Pat n :=
  fun i => match p i with
    | some a => some a
    | none => r i

theorem interPat_zero_free {n : Nat} {p r : Pat (n + 1)} :
    (interPat p r 0 = none) ↔ (p 0 = none ∧ r 0 = none) := by
  cases hp : p 0 with
  | some a => simp [interPat, hp]
  | none => simp [interPat, hp]

/-- **Descomposición del número de libres**: fijar coordenadas de `ρ` en `u` reparte las
coordenadas libres de `u` en «libres en la intersección» y «candidatas» (`diffCount`). -/
theorem freeCount_eq_inter_add_diffCount : (n : Nat) → (u ρ : Pat n) →
    freeCount n (interPat u ρ) + diffCount n u ρ = freeCount n u
  | 0, u, ρ => rfl
  | n + 1, u, ρ => by
      have ih := freeCount_eq_inter_add_diffCount n (fun i => u i.succ) (fun i => ρ i.succ)
      have htail : (fun i : Fin n => interPat u ρ i.succ)
          = interPat (fun i => u i.succ) (fun i => ρ i.succ) := rfl
      show (if interPat u ρ 0 = none then 1 else 0)
          + freeCount n (fun i => interPat u ρ i.succ)
          + ((if u 0 = none ∧ ρ 0 ≠ none then 1 else 0)
            + diffCount n (fun i => u i.succ) (fun i => ρ i.succ))
        = (if u 0 = none then 1 else 0) + freeCount n (fun i => u i.succ)
      rw [htail]
      have h0 := interPat_zero_free (p := u) (r := ρ) (n := n)
      by_cases hu : u 0 = none
      · by_cases hr : ρ 0 = none
        · rw [if_pos (h0.mpr ⟨hu, hr⟩), if_pos hu]
          have hne : ¬ (u 0 = none ∧ ρ 0 ≠ none) := fun hh => absurd hr hh.2
          rw [if_neg hne]
          omega
        · rw [if_neg (fun hh => absurd (h0.mp hh).2 hr), if_pos hu]
          have hp : u 0 = none ∧ ρ 0 ≠ none := ⟨hu, hr⟩
          rw [if_pos hp]
          omega
      · rw [if_neg (fun hh => absurd (h0.mp hh).1 hu), if_neg hu]
        have hne : ¬ (u 0 = none ∧ ρ 0 ≠ none) := fun hh => hu hh.1
        rw [if_neg hne]
        omega

/-! ## La intersección como cubo -/

/-- Con patrones compatibles, la intersección de los cubos es el cubo del patrón
intersección. -/
theorem inCube_interPat {n : Nat} {p r : Pat n} (hc : compatible p r = true)
    (a : Assignment n) :
    inCube (interPat p r) a = true ↔ (inCube p a = true ∧ inCube r a = true) := by
  rw [inCube_eq_true, inCube_eq_true, inCube_eq_true]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i x hx
      exact h i x (by simp [interPat, hx])
    · intro i y hy
      cases hp : p i with
      | some x =>
          have hxy : x = y := (compatible_eq_true p r).mp hc i x y hp hy
          exact h i y (by simp [interPat, hp, hxy])
      | none =>
          exact h i y (by simp [interPat, hp, hy])
  · rintro ⟨hp, hr⟩ i x hix
    cases hpi : p i with
    | some a0 =>
        have h' : interPat p r i = some a0 := by simp [interPat, hpi]
        rw [h'] at hix
        have hax : a0 = x := Option.some.inj hix
        rw [← hax]
        exact hp i a0 hpi
    | none =>
        have h' : interPat p r i = r i := by simp [interPat, hpi]
        rw [h'] at hix
        exact hr i x hix

/-- **Cardinal de la intersección de dos cubos**:
`|Q(p) ∩ Q(r)| = 2^{freeCount (interPat p r)}` si son compatibles, y `0` si no. -/
theorem satCount_inter (n : Nat) (p r : Pat n) :
    satCount n (fun a => inCube p a && inCube r a)
      = if compatible p r then 2 ^ freeCount n (interPat p r) else 0 := by
  by_cases hc : compatible p r = true
  · rw [if_pos hc]
    have hfun : (fun a : Assignment n => inCube p a && inCube r a)
        = fun a => inCube (interPat p r) a := by
      funext a
      apply bool_eq_of_iff
      rw [Bool.and_eq_true]
      exact (inCube_interPat hc a).symm
    rw [hfun, satCount_inCube]
  · rw [if_neg hc]
    have hcf : compatible p r = false := by
      cases h : compatible p r with
      | true => exact absurd h hc
      | false => rfl
    rw [satCount_eq_zero_iff]
    intro a ha
    rw [Bool.and_eq_true] at ha
    have hct : compatible p r = true := (compatible_iff_exists p r).mpr ⟨a, ha.1, ha.2⟩
    rw [hcf] at hct
    exact Bool.noConfusion hct

/-! ## Contribución por término (Prop. 4.2) -/

/-- **Contribución de un término** (Prop. 4.2): el número de puntos de `Q(u) ∩ Q(ρ)` es
`2^{n−k(u)−t}` si `u` concuerda con `ρ`, y 0 si no. -/
theorem covCount_term (n : Nat) (u ρ : Pat n) :
    satCount n (fun a => inCube u a && inCube ρ a)
      = if compatible u ρ then 2 ^ (freeCount n u - diffCount n u ρ) else 0 := by
  rw [satCount_inter n u ρ]
  have hsplit := freeCount_eq_inter_add_diffCount n u ρ
  have hexp : freeCount n (interPat u ρ) = freeCount n u - diffCount n u ρ := by omega
  by_cases hc : compatible u ρ <;> simp [hc, hexp]

/-- **Fórmula exacta de `c(ρ)`** (Prop. 4.2): suma de las contribuciones de los términos
de `U`, cada una `2^{n−k(u)−t}` o 0. -/
theorem covCount_sum_inter {n : Nat} {U : List (Pat n)} (hU : disjFam n U) (ρ : Pat n) :
    covCount n U ρ
      = (U.map (fun u => if compatible u ρ then
            2 ^ (freeCount n u - diffCount n u ρ) else 0)).sum := by
  rw [covCount_sum hU ρ]
  apply congrArg List.sum
  apply map_congr
  intro u
  exact covCount_term n u ρ

/-- Corolario: `c(ρ)` es la suma de los volúmenes de las intersecciones. -/
theorem covCount_eq_sum_inter {n : Nat} {U : List (Pat n)} (hU : disjFam n U) (ρ : Pat n) :
    covCount n U ρ
      = (U.map (fun u => satCount n (fun a => inCube u a && inCube ρ a))).sum :=
  covCount_sum hU ρ

end Riveros.SAT
