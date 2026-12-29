# Capa analítica de Física riveriana (requiere Mathlib)

Estos cuatro ficheros **no** forman parte del paquete `riveros`: el `lakefile.toml` no
declara Mathlib y `lake build` compila sólo `Riveros/*.lean`. Aquí vive la parte del
tratado *Fisica Riveriana* que necesita `ℝ`, derivadas e integrales.

| fichero | líneas | contenido |
|---|---|---|
| `FisicaAnalitica.lean` | 328 | 21 teoremas, 13 defs: Lema 3.5 (BPS: `L_⊥ = Q Q†`), Lema 4.2 (modos cero `ψ_±`), solitón (`ψ_+ = cosh^{−m}`, `Φ = −tanh`), softmax en `ℝ` |
| `IndiceFredholm.lean` | 328 | 23 teoremas, 5 defs: `kerQ_unico` (`dim Ker Q ≤ 1`), `kerQ_kerQdag_cero`, `indice_formula_C2`, `∫ cosh^{−2m} < ∞`, `teorema_C2_soliton` |
| `check_axioms_analitico.lean` | 36 | 37 `#print axioms` de `FisicaAnalitica` |
| `check_axioms_indice.lean` | 30 | 28 `#print axioms` de `IndiceFredholm` |

Los imports son relativos a esta carpeta (`import FisicaAnalitica`), así que hay que tener
`analitico/` en el `LEAN_PATH`. Con Lake y Mathlib ya descargado:

```bash
lake env lean analitico/FisicaAnalitica.lean      # ojo: sin indicar el directorio en LEAN_PATH
```

Si se compila con `lean` a mano (fuera de Lake), añade esta carpeta al `LEAN_PATH` junto al
build de Mathlib, p. ej.

```bash
LEAN_PATH=<mathlib>/.lake/build/lib/lean:analitico lean analitico/check_axioms_analitico.lean
```

Resultado esperado: exit 0 y, en los `#print axioms`, sólo `propext`, `Classical.choice` y
`Quot.sound` (0 `sorryAx`).

**Fuera de alcance** (declarado): la teoría de operadores de Fredholm sobre
`H¹(ℝ) → L²(ℝ)`, la no normalizabilidad de `ψ₋`, la reducción de Schur con gap (ap. D),
`D_KL` (ap. F/K) y el seguimiento adiabático (Teo. 5.15).
