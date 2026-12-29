# Capa analítica de Fisica riveriana (requiere Mathlib)

Lib `Analitico` del paquete `riveros`: la parte del tratado *Fisica Riveriana* que necesita
`ℝ`, derivadas e integrales. `Riveros/` no la necesita (`Init` sólo); aquí sí.

```bash
lake build Analitico    # 4 módulos + Mathlib → 5 845 jobs, exit 0
```

Primera vez, con red: `lake exe cache get` (descarga los oleans de Mathlib `v4.37.1`) y
después `lake build Analitico`. `lake build` a secas compila sólo `Riveros` (no depende de
Mathlib). Auditoría de axiomas:

```bash
lake env lean analitico/check_axioms_analitico.lean   # 34 #print axioms, exit 0
lake env lean analitico/check_axioms_indice.lean      # 28 #print axioms, exit 0
```

Resultado esperado: exit 0, ningún `sorryAx`, y sólo `propext`, `Classical.choice` y
`Quot.sound`.

| fichero | líneas | contenido |
|---|---|---|
| `FisicaAnalitica.lean` | 328 | 21 teoremas, 13 definiciones: Lema 3.5 (BPS: `L_⊥ = Q Q†`), Lema 4.2 (modos cero `ψ_±`), solitón (`ψ_+ = cosh^{−m}`, `Φ = −tanh`), softmax en `ℝ` |
| `IndiceFredholm.lean` | 328 | 23 teoremas, 5 definiciones: `kerQ_unico` (`dim Ker Q ≤ 1`), `kerQ_kerQdag_cero`, `indice_formula_C2`, `∫ cosh^{−2m} < ∞`, `teorema_C2_soliton` |
| `check_axioms_analitico.lean` | 36 | 34 `#print axioms` de `FisicaAnalitica` |
| `check_axioms_indice.lean` | 30 | 28 `#print axioms` de `IndiceFredholm` |

**Fuera de alcance** (declarado): la teoría de operadores de Fredholm sobre
`H¹(ℝ) → L²(ℝ)`, la no normalizabilidad de `ψ₋`, la reducción de Schur con gap
(apéndice D), `D_KL` (ap. F/K) y el seguimiento adiabático (Teo. 5.15).
