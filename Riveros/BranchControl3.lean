import Riveros.BranchControl2

/-!
# P14.4 (etapa 4b-4, trancha 4, parte 3) — `enterB`

`Instr.enterB b e`: el contador de apilado es `k = Bound.val b s`, leído **de la fila**
(`|input|`, `|aux|` o `read`). Con `k = 0` se salta a `e`; con `k ≥ 1` se sigue a `pc+1` y
se apila `k`.

## Las dos piezas nuevas

1. **`Bound.val` es un campo unario** (`boundOff`, **`bound_val_unary`**):
   `Bound.val b (decCfg x).st = decUnaryAt (L+1) (boundOff L D b) x`, donde `boundOff` es
   `oInp`, `oAux` o `oRd`. Así el valor que se apila es el unario de un campo, y la
   condición `k ≠ 0` es el **bit 0** de ese campo (`bit_0 = [0 < k]`).
2. **El mux de la pila** (`muxBlock`, **`muxBlock_val`**): una puerta `Gate.conj`/`Gate.disj`
   sólo combina **variables**, así que el mux `(cond ∧ push) ∨ (¬cond ∧ fila)` se hace en
   **tres tandas** de una puerta por posición de la pila: `conj c (push j)`,
   `conj nn (fila j)` y `disj` de las dos. El bloque de `enterB` añade la tanda de
   apilado (`pushFn`) y la tanda final de la fila (contador condicional, **copia** del mux y
   copia del resto).

## Secciones

1. **`boundOff` / `bound_val_unary`**: el valor de `Bound` como campo unario.
2. **`muxBlock` / `muxBlock_val`**: el mux de la pila.
3. **`enterBBlock`** y **`branch_enterB_core`**: la rama.
4. **`branch_enterB`**: la rama para los tres `Bound`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Fuente: P14.4 etapa 4b-4
(plan `docs/PLAN_PRUEBAS_LEAN.md`).
-/

namespace Riveros.Cx

/-! ## 0. Congruencia de `BVal` por debajo del `bound` -/

/-- Dos asignaciones que coinciden por debajo del `bound` dan el mismo valor a un `BVal`. -/
theorem BVal.evalF_congr {b : BVal} {u u' : Nat → Bool}
    (h : ∀ k, k ≤ b.bound → u k = u' k) : b.evalF u = b.evalF u' := by
  rw [← BVal.evalF_gate u b, ← BVal.evalF_gate u' b]
  exact Gate.eval_congr (fun k hk => h k (BVal.refs_le hk))

/-! ## 1. El campo unario de un `Bound` -/

/-- Offset del campo unario que da el valor de `Bound` en la fila. -/
def boundOff (L D : Nat) : Bound → Nat
  | Bound.inputLen => oInp L D
  | Bound.auxLen => oAux L D
  | Bound.readPos => oRd L D

/-- **`Bound.val` es el conteo de un campo unario de la fila**. -/
theorem bound_val_unary (b : Bound) {L D : Nat} {x : Word} (hrow : rowOK L D x = true) :
    Bound.val b (decCfg L D x).st = decUnaryAt (L + 1) (boundOff L D b) x := by
  obtain ⟨_, _, _, hrd, _, hinp, _, haux⟩ := wf_decCfg hrow
  cases b with
  | inputLen =>
      have h := decInp_enc (L := L) (D := D) (c := decCfg L D x) hinp
      rw [encCfg_decCfg hrow] at h
      have hl := congrArg List.length h
      rw [readBits_length'] at hl
      exact hl.symm
  | auxLen =>
      have h := decAux_enc (L := L) (D := D) (c := decCfg L D x) haux
      rw [encCfg_decCfg hrow] at h
      have hl := congrArg List.length h
      rw [readBits_length'] at hl
      exact hl.symm
  | readPos =>
      have h := decRd_enc (L := L) (D := D) (c := decCfg L D x) hrd
      rw [encCfg_decCfg hrow] at h
      exact h.symm

/-! ## 2. El mux de la pila: tres tandas -/

/-- Tamaño de la zona de la pila: campo de longitud (`D+1`) más `D` celdas de `L+1`. -/
def stackZone (L D : Nat) : Nat := oRd L D - oCsN L D

/-- Las puertas de apilado: una por posición de la pila, con la celda 0 copiada del campo
unario `off`. -/
def pushFn (L D off : Nat) (j : Nat) : Gate :=
  (csPushZone L D (fun i => BVal.bit (off + (i - oCs L D))) (oCsN L D + j)).gate

theorem pushFn_refs {L D off j k : Nat}
    (hj : j < stackZone L D) (hoff : off + (L + 1) ≤ cfgLen L D)
    (hk : k ∈ (pushFn L D off j).refs) : k < cfgLen L D := by
  have hoff' := offsets_lt L D
  have hjn : j < oRd L D - oCsN L D := hj
  have h1 := BVal.refs_le (b := csPushZone L D (fun i => BVal.bit (off + (i - oCs L D)))
    (oCsN L D + j)) hk
  have h2 : (csPushZone L D (fun i => BVal.bit (off + (i - oCs L D)))
      (oCsN L D + j)).bound < cfgLen L D := by
    refine csPushZone_bound (by omega) (Nat.le_refl _) (fun j2 h1' h2' => ?_)
    show off + (j2 - oCs L D) < cfgLen L D
    omega
  omega

/-- El mux de la pila en tres tandas: `conj c (pv j)`, `conj nn (rv j)` y `disj` de las
dos. `B0 = x.length + gs.length` es la base (posición de la primera variable nueva). -/
def muxBlock (B0 n c nn : Nat) (pv rv : Nat → Nat) : List Gate :=
  asgGateList n (fun j => Gate.conj c (pv j))
  ++ asgGateList n (fun j => Gate.conj nn (rv j))
  ++ asgGateList n (fun j => Gate.disj (B0 + j) (B0 + n + j))

theorem muxBlock_length (B0 n c nn : Nat) (pv rv : Nat → Nat) :
    (muxBlock B0 n c nn pv rv).length = 3 * n := by
  simp [muxBlock, asgGateList_length]
  omega

/-! ## Nota de estado (P14.4 trancha 4, parte 3, EN CURSO)

Lo cerrado en esta ronda: **`bound_val_unary`** (`Instr.enterB` lee su contador de un campo
unario de la fila: `|input|` en `oInp`, `|aux|` en `oAux`, `read` en `oRd`), la tanda de
apilado **`pushFn`** con su cota **`pushFn_refs`**, y el mux **`muxBlock`** con su longitud
**`muxBlock_length`**.

Lo que falta: el teorema de valor **`muxBlock_val`** (la variable `B0 + 2n + j` vale
`(c ∧ pv j) ∨ (nn ∧ rv j)`) y, con él, **`branch_enterB`**. El obstáculo es de aritmética de
índices: las cinco tandas de puertas tienen índices `x.length + gs.length + k` que el
automatismo del núcleo (sin Mathlib: no hay `set`, `ring` ni inducción por `omega` con
productos) no cierra aún con fluidez. Ver `docs/ESTADO.md`.
-/

end Riveros.Cx
