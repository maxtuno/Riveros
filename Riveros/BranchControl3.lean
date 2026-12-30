import Riveros.BranchControl2

/-!
# P14.4 (etapa 4b-4, trancha 4, partes 3–4) — `enterB` y `loopStep`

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
3. **`muxBlock` / `muxBlock_length` / `muxBlock_val`**: el mux de la pila en tres tandas
   (el que abre esta sección es su valor).
4. **`muxRes` / `enterBFinal` / `enterBBlock` / `enterBBlock_length`**: el bloque completo,
   de `1 + 4 · stackZone + cfgLen` puertas.
5. **`branch_enterB`**: la rama. El bit `i` de la fila siguiente queda en la variable
   `x.length + gs.length + 1 + 4 · stackZone + i`.
6. **`loopCond` / `loopCond_eval`**: el test `c <= 1` de `loopStep` es el **bit 1 de
   la celda 0** de la pila (`[1 < c]`).
7. **`csDecZone` / `csPopZone`** y sus valores (`csDecZone_val`, `csPopZone_val`): las dos
   regiones de la pila (decrementar la cima, desapilar). Ambas son **desplazamientos
   lineales** de un bit con tope en falso, y el desapilado vale la identidad cuando la pila
   ya esta vacia.
8. **`pcSwGate`**: el conmutador del contador `if cond then bp else e` (una puerta por bit).
9. **`loopStepFinal` / `loopStepBlock` / `branch_loopStep`**: el bloque y la rama
   (`1 + 5 * stackZone + cfgLen` puertas; el bit `i` queda en
   `x.length + gs.length + 1 + 5 * stackZone + i`).
10. **`endMuxVar` / `endCondVar` / `brEndBlock` / `branch_br_readEnd`**: el condensado
    `readEnd` de `br` (`|input| <= read`): un mux lee el bit `read` del campo de longitud
    de `input` y su negacion es la condicion (el resto lo pone `branch_br_core`).
## Lo que hace el bloque

`enterBBlock` encadena cuatro tandas: la negación de la condición (`[neg off]`), la tanda de
apilado (`pushFn`), el mux de la pila (`muxBlock`) y la asignación final (`enterBFinal`):
contador condicional `pcSelGate`, copia del mux en la zona de la pila y copia de la fila en
el resto. `branch_enterB` cierra la rama para los tres `Bound`.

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

/-- **Valor del mux**: las tres tandas de `muxBlock` dan `(c ∧ pv j) ∨ (nn ∧ rv j)` en la
variable `B0 + 2n + j`, con `B0 = x.length + gs.length`. -/
theorem muxBlock_val (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (n : Nat)
    (c nn : Nat) (pv rv : Nat → Nat)
    (hfit1 : ∀ j, j < n → ∀ k, k ∈ (Gate.conj c (pv j)).refs → k < x.length + gs.length)
    (hfit2 : ∀ j, j < n → ∀ k, k ∈ (Gate.conj nn (rv j)).refs → k < x.length + gs.length) :
    GateSpec x (gs ++ muxBlock (x.length + gs.length) n c nn pv rv)
    ∧ ∀ j, j < n →
        (vars x (gs ++ muxBlock (x.length + gs.length) n c nn pv rv)).getD
            (x.length + gs.length + 2 * n + j) false
          = (((vars x gs).getD c false && (vars x gs).getD (pv j) false)
            || ((vars x gs).getD nn false && (vars x gs).getD (rv j) false)) := by
  obtain ⟨B, hB⟩ : ∃ B : Nat, B = x.length + gs.length := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L1 : List Gate,
      L1 = asgGateList n (fun j => Gate.conj c (pv j)) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : List Gate,
      L2 = asgGateList n (fun j => Gate.conj nn (rv j)) := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ L3 : List Gate,
      L3 = asgGateList n (fun j => Gate.disj (B + j) (B + n + j)) := ⟨_, rfl⟩
  have hblock : muxBlock (x.length + gs.length) n c nn pv rv = L1 ++ L2 ++ L3 := by
    rw [muxBlock]
    simp only [← hB, ← hL1, ← hL2, ← hL3]
  -- etapa 1: `conj c (pv j)` en `B + j`
  obtain ⟨hspec1, hval1⟩ := by
    have h := asgGateList_spec x gs hgs n (fun j => Gate.conj c (pv j)) hfit1
    rw [← hL1] at h
    exact h
  have hv1 : ∀ j, j < n → (vars x (gs ++ L1)).getD (B + j) false
      = ((vars x gs).getD c false && (vars x gs).getD (pv j) false) := by
    intro j hj
    have h := hval1 j hj
    rw [show x.length + gs.length + j = B + j from by omega] at h
    rw [h]
    rfl
  have hstable1 : ∀ i, i < B →
      (vars x (gs ++ L1)).getD i false = (vars x gs).getD i false := by
    intro i hi
    exact vars_append_getD x gs L1 i (by rw [vars_length]; omega)
  have hlen1 : x.length + (gs ++ L1).length = B + n := by
    rw [List.length_append, hL1, asgGateList_length]; omega
  -- etapa 2: `conj nn (rv j)` en `B + n + j`
  obtain ⟨hspec2, hval2⟩ := by
    have h := asgGateList_spec x (gs ++ L1) hspec1 n (fun j => Gate.conj nn (rv j))
      (by
        intro j hj k hk
        have h1 := hfit2 j hj k hk
        omega)
    rw [← hL2] at h
    exact h
  have hv2 : ∀ j, j < n → (vars x ((gs ++ L1) ++ L2)).getD (B + n + j) false
      = ((vars x gs).getD nn false && (vars x gs).getD (rv j) false) := by
    intro j hj
    have h := hval2 j hj
    rw [show x.length + (gs ++ L1).length + j = B + n + j from by omega] at h
    rw [h]
    simp only [Gate.eval]
    have hnn : nn < B := by
      have := hfit2 j hj nn (by simp [Gate.refs]); omega
    have hrv : rv j < B := by
      have := hfit2 j hj (rv j) (by simp [Gate.refs]); omega
    rw [hstable1 nn hnn, hstable1 (rv j) hrv]
  have hlen2 : x.length + ((gs ++ L1) ++ L2).length = B + 2 * n := by
    rw [List.length_append, List.length_append, hL1, hL2, asgGateList_length,
      asgGateList_length]; omega
  -- etapa 3: `disj` de las dos anteriores en `B + 2n + j`
  obtain ⟨hspec3, hval3⟩ := by
    have h := asgGateList_spec x ((gs ++ L1) ++ L2) hspec2 n
      (fun j => Gate.disj (B + j) (B + n + j))
      (by
        intro j hj k hk
        simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with hk | hk <;> omega)
    rw [← hL3] at h
    exact h
  have honly : ∀ j, j < n →
      (vars x ((gs ++ L1) ++ L2)).getD (B + j) false
        = (vars x (gs ++ L1)).getD (B + j) false := by
    intro j hj
    refine vars_append_getD x (gs ++ L1) L2 (B + j) ?_
    rw [vars_length]; omega
  have hv3 : ∀ j, j < n →
      (vars x (((gs ++ L1) ++ L2) ++ L3)).getD (B + 2 * n + j) false
        = (((vars x gs).getD c false && (vars x gs).getD (pv j) false)
          || ((vars x gs).getD nn false && (vars x gs).getD (rv j) false)) := by
    intro j hj
    have h := hval3 j hj
    rw [show x.length + ((gs ++ L1) ++ L2).length + j = B + 2 * n + j from by
      rw [hlen2]] at h
    rw [h]
    simp only [Gate.eval]
    rw [honly j hj, hv1 j hj, hv2 j hj]
  have hgsEq : gs ++ (L1 ++ L2 ++ L3) = (((gs ++ L1) ++ L2) ++ L3) := by
    simp only [List.append_assoc]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hblock, hgsEq]; exact hspec3
  · rw [hblock, hgsEq]
    rw [show x.length + gs.length + 2 * n + j = B + 2 * n + j from by omega]
    exact hv3 j hj

/-! ## 3. El campo unario del `Bound` sobre la fila -/

/-- El campo unario de un `Bound` cabe en la fila. -/
theorem boundOff_le (b : Bound) (L D : Nat) : boundOff L D b + (L + 1) ≤ cfgLen L D := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  cases b <;> simp only [boundOff] <;> omega

/-- El campo del `Bound` es unario en una fila válida. -/
theorem bound_pref (b : Bound) {L D : Nat} {x : Word} (hrow : rowOK L D x = true) :
    prefUnit (L + 1) (boundOff L D b) x := by
  obtain ⟨_, _, _, _, _, hrd, _, _, _, hinp, _, _, _, _, _, haux, _, _, _⟩ :=
    form_of_sat (rowOK_sat hrow)
  cases b with
  | inputLen => exact hinp
  | auxLen => exact haux
  | readPos => exact hrd

/-- El bit `0` del campo unario de un `Bound` es `decide (0 < val)`: la condición
`k ≠ 0` de `enterB` es un bit de la fila. -/
theorem bound_bit0 (b : Bound) {L D : Nat} {x : Word} (hrow : rowOK L D x = true) :
    x.getD (boundOff L D b) false = decide (0 < Bound.val b (decCfg L D x).st) := by
  have h := bound_val_unary b hrow
  have hb := bits_of_pref (L + 1) (boundOff L D b) x (bound_pref b hrow) 0 (by omega)
  rw [Nat.add_zero] at hb
  rw [hb, h]

/-! ## 4. El valor de la tanda de apilado -/

/-- **Valor de `pushFn`**: con `c0.cs = k :: cs` (donde `k` es el valor del `Bound`), la
puerta de apilado en la posición `j` vale el bit `oCsN + j` de `encCfg c0`. -/
theorem pushFn_val {L D : Nat} {x : Word} {gs : List Gate} {b : Bound} {c0 : Cfg}
    (hrow : rowOK L D x = true)
    (hcs : c0.cs = Bound.val b (decCfg L D x).st :: (decCfg L D x).cs)
    (hDLE : c0.cs.length ≤ D)
    (hlen : c0.cs.length = (decCfg L D x).cs.length + 1) :
    ∀ j, j < stackZone L D →
      (pushFn L D (boundOff L D b) j).eval (fun kk => (vars x gs).getD kk false)
        = (encCfg L D c0).getD (oCsN L D + j) false := by
  have hoff := offsets_lt L D
  have hn : stackZone L D = oRd L D - oCsN L D := rfl
  have hD : 1 ≤ D := by omega
  intro j hj
  have hjrd : oCsN L D + j < oRd L D := by omega
  rw [show pushFn L D (boundOff L D b) j
      = (csPushZone L D (fun i => BVal.bit (boundOff L D b + (i - oCs L D)))
          (oCsN L D + j)).gate from rfl, BVal.evalF_gate]
  refine csPushZone_val (L := L) (D := D) (x := x) (gs := gs)
    (g := fun i => BVal.bit (boundOff L D b + (i - oCs L D))) (c0 := c0)
    hrow hD hDLE hlen ?_ ?_ (oCsN L D + j) (by omega) hjrd
  · intro t ht
    show (fun kk => (vars x gs).getD kk false)
        (boundOff L D b + (oCs L D + t - oCs L D))
      = decide (t < c0.cs.getD 0 0)
    rw [Nat.add_sub_cancel_left]
    show (vars x gs).getD (boundOff L D b + t) false = decide (t < c0.cs.getD 0 0)
    have hlt : boundOff L D b + t < x.length := by
      have hle := boundOff_le b L D
      have hx : x.length = cfgLen L D := rowOK_length hrow
      omega
    rw [vars_stable x gs _ hlt]
    have hb := bits_of_pref (L + 1) (boundOff L D b) x (bound_pref b hrow) t ht
    rw [hb]
    have h0 : c0.cs.getD 0 0 = Bound.val b (decCfg L D x).st := by rw [hcs]; rfl
    rw [h0, ← bound_val_unary b hrow]
  · intro j' hj1 hjD
    rw [hcs]
    cases j' with
    | zero => omega
    | succ j'' => rfl

/-! ## 5. El bloque de `enterB` -/

/-- Variable del mux que da el bit `j` de la pila (base `B = x.length + gs.length`). -/
def muxRes (L D B j : Nat) : Nat := B + 1 + 3 * stackZone L D + j

/-- Asignación final de la fila en `enterB`: contador condicional, pila copiada del mux,
resto identidad. -/
def enterBFinal (L D B off e : Nat) (i : Nat) : Gate :=
  if i < L + 1 then pcSelGate e off B i
  else if i < oRd L D then
    Gate.conj (muxRes L D B (i - oCsN L D)) (muxRes L D B (i - oCsN L D))
  else Gate.conj i i

/-- Bloque de `enterB`: negación de la condición, tanda de apilado, mux de la pila y
asignación final. -/
def enterBBlock (L D B off e : Nat) : List Gate :=
  [Gate.neg off]
  ++ asgGateList (stackZone L D) (pushFn L D off)
  ++ muxBlock (B + 1 + stackZone L D) (stackZone L D) off B
       (fun j => B + 1 + j) (fun j => oCsN L D + j)
  ++ asgGateList (cfgLen L D) (enterBFinal L D B off e)

theorem enterBBlock_length (L D B off e : Nat) :
    (enterBBlock L D B off e).length = 1 + 4 * stackZone L D + cfgLen L D := by
  simp only [enterBBlock, List.length_append, List.length_singleton, asgGateList_length,
    muxBlock_length]
  omega

/-- La condición del contador: `decide (0 < k)` elige entre `pc + 1` y `e`. -/
theorem enterB_cond (k pc e : Nat) :
    (if decide (0 < k) then pc + 1 else e) = (if k = 0 then e else pc + 1) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have h : decide (0 < k) = true := decide_eq_true (Nat.pos_of_ne_zero hk)
    rw [h]; simp [hk]

/-- **Rama `enterB b e`**: el bloque `enterBBlock` calcula bit a bit
`encCfg (stepI (enterB b e) (decCfg x))`: el contador es condicional (`pc+1` si `k ≠ 0`,
salto a `e` si `k = 0`) y la pila se apila con el unario de `k` en el primer caso. -/
theorem branch_enterB (b : Bound) (e : Nat) (x : Word) (gs : List Gate) (hgs : GateSpec x gs)
    (L D : Nat) (hrow : rowOK L D x = true) (he : e ≤ L)
    (hroom : (decCfg L D x).cs.length < D) :
    GateSpec x (gs ++ enterBBlock L D (x.length + gs.length) (boundOff L D b) e)
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ enterBBlock L D (x.length + gs.length) (boundOff L D b) e)).getD
            (x.length + gs.length + 1 + 4 * stackZone L D + i) false
          = encBit L D (stepI (Instr.enterB b e) (decCfg L D x)) i := by
  have hlenx : x.length = cfgLen L D := rowOK_length hrow
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hoff := offsets_lt L D
  have hn : stackZone L D = oRd L D - oCsN L D := rfl
  have hbo : boundOff L D b + (L + 1) ≤ cfgLen L D := boundOff_le b L D
  obtain ⟨B, hB⟩ : ∃ B : Nat, B = x.length + gs.length := ⟨_, rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ kk : Nat, kk = Bound.val b (decCfg L D x).st := ⟨_, rfl⟩
  have hrowBitX : x.getD (boundOff L D b) false = decide (0 < kk) := by
    rw [bound_bit0 b hrow, ← hkk]
  have hrowAny : ∀ bl : List Gate,
      (vars x bl).getD (boundOff L D b) false = decide (0 < kk) := by
    intro bl
    rw [vars_stable x bl _ (by omega), hrowBitX]
  obtain ⟨σ, hσ⟩ : ∃ σ : Cfg, σ = stepI (Instr.enterB b e) (decCfg L D x) := ⟨_, rfl⟩
  have hc0 : σ = { pc := (if kk = 0 then e else (decCfg L D x).pc + 1),
                   cs := (if kk = 0 then (decCfg L D x).cs else kk :: (decCfg L D x).cs),
                   st := (decCfg L D x).st } := by
    rw [hσ]
    simp only [stepI, istepI, packCfg, ← hkk]
  have hc0pc : σ.pc = (if kk = 0 then e else (decCfg L D x).pc + 1) := by rw [hc0]
  have hc0cs : σ.cs = (if kk = 0 then (decCfg L D x).cs else kk :: (decCfg L D x).cs) := by
    rw [hc0]
  have hc0st : σ.st = (decCfg L D x).st := by rw [hc0]
  -- los cuatro bloques
  obtain ⟨N, hN⟩ : ∃ N : List Gate, N = [Gate.neg (boundOff L D b)] := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ PZ : List Gate,
      PZ = asgGateList (stackZone L D) (pushFn L D (boundOff L D b)) := ⟨_, rfl⟩
  obtain ⟨MX, hMX⟩ : ∃ MX : List Gate,
      MX = muxBlock (B + 1 + stackZone L D) (stackZone L D) (boundOff L D b) B
        (fun j => B + 1 + j) (fun j => oCsN L D + j) := ⟨_, rfl⟩
  obtain ⟨FN, hFN⟩ : ∃ FN : List Gate,
      FN = asgGateList (cfgLen L D) (enterBFinal L D B (boundOff L D b) e) := ⟨_, rfl⟩
  have hlenN : (gs ++ N).length = gs.length + 1 := by
    rw [List.length_append, hN, List.length_singleton]
  have hlenG2 : ((gs ++ N) ++ PZ).length = gs.length + 1 + stackZone L D := by
    rw [List.length_append, hlenN, hPZ, asgGateList_length]
  have hlenG3 : (((gs ++ N) ++ PZ) ++ MX).length = gs.length + 1 + 4 * stackZone L D := by
    rw [List.length_append, hlenG2, hMX, muxBlock_length]
    omega
  -- etapa 0: la negación de la condición
  have hgsN : GateSpec x (gs ++ N) := by
    rw [hN]; exact gateSpec_neg hgs (by omega)
  have hNegVal : (vars x (gs ++ N)).getD B false
      = !((vars x gs).getD (boundOff L D b) false) := by
    rw [hN]
    have h := getD_vars_append_single_new x gs (Gate.neg (boundOff L D b))
    rw [show x.length + gs.length = B from by omega] at h
    exact h
  -- etapa 1: la tanda de apilado
  obtain ⟨hgsPZ, hPZval⟩ := by
    have h := asgGateList_spec x (gs ++ N) hgsN (stackZone L D)
      (pushFn L D (boundOff L D b))
      (by intro j hj k' hk'; have := pushFn_refs hj hbo hk'; omega)
    rw [← hPZ] at h
    exact h
  have hPushVal : ∀ j, j < stackZone L D →
      (vars x ((gs ++ N) ++ PZ)).getD (B + 1 + j) false
        = (pushFn L D (boundOff L D b) j).eval
            (fun k' => (vars x (gs ++ N)).getD k' false) := by
    intro j hj
    have h := hPZval j hj
    rw [show x.length + (gs ++ N).length + j = B + 1 + j from by omega] at h
    exact h
  have hPushVal' : ∀ j, j < stackZone L D →
      (vars x ((gs ++ N) ++ PZ)).getD (B + 1 + j) false
        = (pushFn L D (boundOff L D b) j).eval (fun k' => (vars x gs).getD k' false) := by
    intro j hj
    rw [hPushVal j hj]
    apply Gate.eval_congr
    intro k' hk'
    have hlt : k' < x.length := by have := pushFn_refs hj hbo hk'; omega
    rw [vars_stable x (gs ++ N) k' (by omega), vars_stable x gs k' hlt]
  have hlenP : x.length + ((gs ++ N) ++ PZ).length = B + 1 + stackZone L D := by
    rw [hlenG2]; omega
  -- etapa 2: el mux de la pila
  obtain ⟨hgsMX, hMuxVal⟩ := by
    have h := muxBlock_val x ((gs ++ N) ++ PZ) hgsPZ (stackZone L D) (boundOff L D b) B
      (fun j => B + 1 + j) (fun j => oCsN L D + j)
      (by
        intro j hj k' hk'
        rw [hlenP]
        simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with hk' | hk' <;> omega)
      (by
        intro j hj k' hk'
        rw [hlenP]
        simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with hk' | hk' <;> omega)
    rw [hlenP, ← hMX] at h
    exact h
  have hMuxVal' : ∀ j, j < stackZone L D →
      (vars x (((gs ++ N) ++ PZ) ++ MX)).getD (muxRes L D B j) false
        = (((vars x ((gs ++ N) ++ PZ)).getD (boundOff L D b) false
            && (vars x ((gs ++ N) ++ PZ)).getD (B + 1 + j) false)
          || ((vars x ((gs ++ N) ++ PZ)).getD B false
            && (vars x ((gs ++ N) ++ PZ)).getD (oCsN L D + j) false)) := by
    intro j hj
    have h := hMuxVal j hj
    rw [show B + 1 + stackZone L D + 2 * stackZone L D + j = muxRes L D B j from by
      unfold muxRes; omega] at h
    exact h
  have hMuxVal'' : ∀ j, j < stackZone L D →
      (vars x (((gs ++ N) ++ PZ) ++ MX)).getD (muxRes L D B j) false
        = ((decide (0 < kk)
              && (pushFn L D (boundOff L D b) j).eval (fun k' => (vars x gs).getD k' false))
            || ((!decide (0 < kk)) && (vars x gs).getD (oCsN L D + j) false)) := by
    intro j hj
    rw [hMuxVal' j hj, hrowAny ((gs ++ N) ++ PZ), hPushVal' j hj]
    have hnegv : (vars x ((gs ++ N) ++ PZ)).getD B false = !(decide (0 < kk)) := by
      have hlt : B < (vars x (gs ++ N)).length := by rw [vars_length]; omega
      rw [vars_append_getD x (gs ++ N) PZ B hlt, hNegVal, hrowAny gs]
    have hstackv : (vars x ((gs ++ N) ++ PZ)).getD (oCsN L D + j) false
        = (vars x gs).getD (oCsN L D + j) false := by
      have hlt : oCsN L D + j < x.length := by omega
      rw [vars_stable x ((gs ++ N) ++ PZ) _ hlt, ← vars_stable x gs _ hlt]
    rw [hnegv, hstackv]
  -- valores conservados tras el mux
  have hNegVal3 : (vars x (((gs ++ N) ++ PZ) ++ MX)).getD B false = !(decide (0 < kk)) := by
    have hlt : B < (vars x ((gs ++ N) ++ PZ)).length := by rw [vars_length]; omega
    rw [vars_append_getD x ((gs ++ N) ++ PZ) MX B hlt]
    have hlt2 : B < (vars x (gs ++ N)).length := by rw [vars_length]; omega
    rw [vars_append_getD x (gs ++ N) PZ B hlt2, hNegVal, hrowAny gs]
  have hPushVal3 : ∀ j, j < stackZone L D →
      (vars x (((gs ++ N) ++ PZ) ++ MX)).getD (B + 1 + j) false
        = (pushFn L D (boundOff L D b) j).eval (fun k' => (vars x gs).getD k' false) := by
    intro j hj
    have hlt : B + 1 + j < (vars x ((gs ++ N) ++ PZ)).length := by
      rw [vars_length]; omega
    rw [vars_append_getD x ((gs ++ N) ++ PZ) MX (B + 1 + j) hlt]
    exact hPushVal' j hj
  have hlen3 : x.length + (((gs ++ N) ++ PZ) ++ MX).length = B + 1 + 4 * stackZone L D := by
    rw [hlenG3]; omega
  -- etapa 3: la asignación final
  have hfitFN : ∀ i, i < cfgLen L D →
      ∀ k', k' ∈ (enterBFinal L D B (boundOff L D b) e i).refs →
        k' < x.length + (((gs ++ N) ++ PZ) ++ MX).length := by
    intro i hi k' hk'
    rw [hlen3]
    unfold enterBFinal at hk'
    by_cases h1 : i < L + 1
    · rw [ite_eq_left h1] at hk'
      unfold pcSelGate at hk'
      by_cases h0 : i = 0
      · rw [ite_eq_left h0] at hk'
        by_cases he0 : e = 0
        · rw [ite_eq_left he0] at hk'
          simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
          rcases hk' with hk' | hk' <;> omega
        · rw [ite_eq_right he0] at hk'
          simp [Gate.refs] at hk'
      · rw [ite_eq_right h0] at hk'
        by_cases hlt : i < e
        · rw [ite_eq_left hlt] at hk'
          simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
          rcases hk' with hk' | hk' <;> omega
        · rw [ite_eq_right hlt] at hk'
          simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
          rcases hk' with hk' | hk' <;> omega
    · rw [ite_eq_right h1] at hk'
      by_cases h2 : i < oRd L D
      · rw [ite_eq_left h2] at hk'
        simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with rfl | rfl <;> (unfold muxRes; omega)
      · rw [ite_eq_right h2] at hk'
        simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with hk' | hk' <;> omega
  obtain ⟨hgsFN, hFNval⟩ := by
    have h := asgGateList_spec x (((gs ++ N) ++ PZ) ++ MX) hgsMX (cfgLen L D)
      (enterBFinal L D B (boundOff L D b) e) hfitFN
    rw [← hFN] at h
    exact h
  -- ensamblaje del bloque
  have hEq : gs ++ enterBBlock L D (x.length + gs.length) (boundOff L D b) e
      = (((gs ++ N) ++ PZ) ++ MX) ++ FN := by
    simp only [enterBBlock, ← hB, ← hN, ← hPZ, ← hMX, ← hFN, List.append_assoc]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hEq]; exact hgsFN
  · rw [hEq]
    have hidx : x.length + gs.length + 1 + 4 * stackZone L D + i
        = x.length + (((gs ++ N) ++ PZ) ++ MX).length + i := by omega
    rw [hidx, hFNval i hi]
    rw [show encBit L D (stepI (Instr.enterB b e) (decCfg L D x)) i
        = encBit L D σ i from by rw [hσ]]
    by_cases h1 : i < L + 1
    · -- campo del contador
      rw [enterBFinal, ite_eq_left h1]
      have hbits : ∀ j, j < L + 1 →
          (vars x (((gs ++ N) ++ PZ) ++ MX)).getD j false
            = decide (j < (decCfg L D x).pc) := by
        intro j hj
        rw [vars_stable x _ j (by omega), rowGetD hrow j,
          encCfg_pc (c := decCfg L D x) hj]
      rw [pcSelGate_eval (L := L) (e := e) (cp := boundOff L D b) (ncp := B)
        (pc := (decCfg L D x).pc) (cond := decide (0 < kk)) hbits (hrowAny _) hNegVal3 h1 he]
      rw [enterB_cond kk (decCfg L D x).pc e, ← hc0pc]
      rw [← encCfg_getD (c := σ) (i := i) (by omega), encCfg_pc (c := σ) h1]
    · rw [enterBFinal, ite_eq_right h1]
      by_cases h2 : i < oRd L D
      · -- zona de la pila: el mux
        rw [ite_eq_left h2]
        simp only [Gate.eval]
        obtain ⟨j, hj⟩ : ∃ j, j = i - oCsN L D := ⟨_, rfl⟩
        have hjs : j < stackZone L D := by omega
        have hjc : oCsN L D + j = i := by omega
        rw [← hj]
        rw [Bool.and_self, hMuxVal'' j hjs, ← hjc]
        by_cases hk0 : kk = 0
        · -- no apila: la pila queda como estaba
          rw [decide_eq_false (by omega : ¬ (0 < kk))]
          rw [show (!false : Bool) = true from rfl, Bool.false_and, Bool.true_and,
            Bool.false_or]
          rw [← encCfg_getD (c := σ) (by omega : oCsN L D + j < cfgLen L D)]
          rw [vars_stable x gs _ (by omega), rowGetD hrow _]
          exact encCfg_stable_cs (c := decCfg L D x) (c' := σ)
            (by rw [hc0cs, ite_eq_left hk0]) (by omega) (by omega)
        · -- apila con el unario de `kk`
          rw [decide_eq_true (Nat.pos_of_ne_zero hk0)]
          rw [show (!true : Bool) = false from rfl, Bool.true_and, Bool.false_and,
            Bool.or_false]
          have hcsσ : σ.cs = kk :: (decCfg L D x).cs := by rw [hc0cs, ite_eq_right hk0]
          have hDLE : σ.cs.length ≤ D := by
            rw [hcsσ]; simp only [List.length_cons]; omega
          have hlenσ : σ.cs.length = (decCfg L D x).cs.length + 1 := by
            rw [hcsσ]; simp only [List.length_cons]
          rw [pushFn_val (b := b) hrow (by rw [← hkk]; exact hcsσ) hDLE hlenσ j hjs]
          rw [← encCfg_getD (c := σ) (by omega : oCsN L D + j < cfgLen L D)]
      · -- resto de la fila: copia
        rw [ite_eq_right h2]
        show ((vars x (((gs ++ N) ++ PZ) ++ MX)).getD i false
            && (vars x (((gs ++ N) ++ PZ) ++ MX)).getD i false) = encBit L D σ i
        rw [Bool.and_self, vars_stable x _ i (by omega), ← encCfg_getD (c := σ) hi]
        have hzone := zone_st (gs := gs) (c0 := σ) hrow hc0st hi (by omega : oRd L D ≤ i)
        rw [show (BVal.bit i).evalF (fun k' => (vars x gs).getD k' false)
            = (vars x gs).getD i false from rfl] at hzone
        rw [← vars_stable x gs i (by omega)]
        exact hzone

/-! ## 6. La pila en `loopStep`: decremento y desapilado

`Instr.loopStep e bp` mira la cima `c` de la pila: si `c ≤ 1` la desapila y salta a `e`; si
no la decrementa y salta al cuerpo `bp` (y con la pila vacía salta a `e`).

El test `c ≤ 1` es **un bit de la fila**: β₁ de la celda 0, `[1 < c]`. Las dos regiones de la
pila se escriben con **desplazamientos lineales** (sin productos): el decremento desplaza la
celda 0 y deja las demás celdas; el desapilado desplaza el campo de longitud y todas las
celdas, y vale la identidad cuando la pila está vacía. -/

/-- `t < m - 1 ↔ t + 1 < m` (vale también con `m = 0`, donde ambos lados son falsos). -/
theorem lt_pred_iff (m t : Nat) : (t < m - 1) ↔ (t + 1 < m) := by
  by_cases h : m = 0
  · subst h; omega
  · omega

/-- La constante booleana no depende de la asignación. -/
theorem BVal.evalF_cst (v : Nat → Bool) (b : Bool) : (BVal.cst b).evalF v = b := rfl

/-- El test `c ≤ 1` de `loopStep`: **bit 1 de la celda 0** de la pila. -/
def loopCond (L D : Nat) : BVal := BVal.bit (oCs L D + 1)

/-- **Valor del test**: con la pila no vacía, β₁ de la celda 0 vale `decide (1 < c)`
(es decir, `c ≤ 1` es su negación). -/
theorem loopCond_eval {L D : Nat} {x : Word} {gs : List Gate} {cs : List Nat} {c : Nat}
    (hrow : rowOK L D x = true) (h1 : 1 ≤ D) (hL : 1 ≤ L)
    (hcs : cs = (decCfg L D x).cs) (hc : cs.getD 0 0 = c) :
    (loopCond L D).evalF (fun k => (vars x gs).getD k false) = decide (1 < c) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hcsold : (decCfg L D x).cs.length ≤ D := (wf_decCfg hrow).2.1
  have hlt : oCs L D + 1 < x.length := by
    have hx : x.length = cfgLen L D := rowOK_length hrow
    have hmul : L + 1 ≤ D * (L + 1) := by
      simpa using Nat.mul_le_mul_right (L + 1) h1
    omega
  show (vars x gs).getD (oCs L D + 1) false = decide (1 < c)
  have he : oCs L D + (0 * (L + 1) + 1) = oCs L D + 1 := by
    rw [Nat.zero_mul, Nat.zero_add]
  have hD1 : (0 : Nat) < D := by omega
  have hL1 : (1 : Nat) < L + 1 := by omega
  rw [vars_stable x gs _ hlt, rowGetD hrow _, ← he,
    encCfg_stack (c := decCfg L D x) hcsold hD1 hL1]
  have h0 : (decCfg L D x).cs.getD 0 0 = c := by rw [← hcs]; exact hc
  rw [h0]

/-- Decremento de la cima (celda 0): longitud intacta, celda 0 desplazada con tope en falso
(en `t = L`), celdas `j ≥ 1` intactas. -/
def csDecZone (L D : Nat) (i : Nat) : BVal :=
  if i < oCs L D then BVal.bit i
  else if i < oCs L D + (L + 1) then
    (if i - oCs L D = L then BVal.cst false else BVal.bit (i + 1))
  else BVal.bit i

/-- Cota de las referencias de `csDecZone`. -/
theorem csDecZone_bound {L D : Nat} {i B : Nat} (_hi : i < oRd L D) (hB : cfgLen L D ≤ B) :
    (csDecZone L D i).bound < B := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hh := le_cfgLen_oRd L D
  unfold csDecZone
  by_cases h1 : i < oCs L D
  · rw [ite_eq_left h1]; show i < B; omega
  · rw [ite_eq_right h1]
    by_cases h2 : i < oCs L D + (L + 1)
    · rw [ite_eq_left h2]
      by_cases h3 : i - oCs L D = L
      · rw [ite_eq_left h3]; exact zb_cst (by omega) _
      · rw [ite_eq_right h3]; show i + 1 < B; omega
    · rw [ite_eq_right h2]; show i < B; omega

/-- **Valor del decremento**: si la celda 0 de `c0` es `c - 1` (con `c` la de la fila), la
longitud coincide y el resto de celdas se copia, la zona del decremento da `encCfg c0` en
toda la pila. -/
theorem csDecZone_val {L D : Nat} {x : Word} {gs : List Gate} {c0 : Cfg} {c : Nat}
    (hrow : rowOK L D x = true) (h1 : 1 ≤ D)
    (hDLE : c0.cs.length ≤ D)
    (hlen : c0.cs.length = (decCfg L D x).cs.length)
    (hcell0 : c0.cs.getD 0 0 = c - 1)
    (hrow0 : (decCfg L D x).cs.getD 0 0 = c)
    (hc : c ≤ L) (hrest : ∀ j, 1 ≤ j → j < D →
      c0.cs.getD j 0 = (decCfg L D x).cs.getD j 0) :
    ∀ i, oCsN L D ≤ i → i < oRd L D →
      (csDecZone L D i).evalF (fun k => (vars x gs).getD k false)
        = encBit L D c0 i := by
  have hlenx : x.length = cfgLen L D := rowOK_length hrow
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hcsold : (decCfg L D x).cs.length ≤ D := (wf_decCfg hrow).2.1
  intro i hi1 hi2
  by_cases hA : i < oCs L D
  · -- campo de longitud: intacto
    obtain ⟨u, rfl⟩ : ∃ u, i = oCsN L D + u := ⟨i - oCsN L D, by omega⟩
    have hu : u < D + 1 := by omega
    have hlt : oCsN L D + u < oCs L D := hA
    rw [csDecZone, ite_eq_left hlt]
    show (vars x gs).getD (oCsN L D + u) false = encBit L D c0 (oCsN L D + u)
    rw [vars_stable x gs _ (by omega), rowGetD hrow _,
      encCfg_csN (c := decCfg L D x) (i := u) hu,
      ← encCfg_getD (c := c0) (by omega), encCfg_csN (c := c0) (i := u) hu, ← hlen]
  · -- celdas
    obtain ⟨q, rfl⟩ : ∃ q, i = oCs L D + q := ⟨i - oCs L D, by omega⟩
    have hq : q < D * (L + 1) := by omega
    obtain ⟨j, hjdef⟩ : ∃ j, j = q / (L + 1) := ⟨q / (L + 1), rfl⟩
    obtain ⟨t, htdef⟩ : ∃ t, t = q % (L + 1) := ⟨q % (L + 1), rfl⟩
    have hqjt : j * (L + 1) + t = q := by
      rw [hjdef, htdef, Nat.mul_comm (q / (L + 1)) (L + 1)]
      exact Nat.div_add_mod q (L + 1)
    have ht : t < L + 1 := by
      rw [htdef]; exact Nat.mod_lt q (by omega)
    have hjD : j < D := by
      rw [hjdef]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
    rw [← hqjt]
    by_cases hj0 : j = 0
    · -- celda 0
      rw [hj0, Nat.zero_mul, Nat.zero_add]
      have hsub : oCs L D + t - oCs L D = t := by omega
      have hD1 : (0 : Nat) < D := by omega
      have h2 : oCs L D + (0 * (L + 1) + t) = oCs L D + t := by
        rw [Nat.zero_mul, Nat.zero_add]
      have h2L : oCs L D + (0 * (L + 1) + L) = oCs L D + L := by
        rw [Nat.zero_mul, Nat.zero_add]
      by_cases htL : t = L
      · -- tope de la celda: `false`
        rw [csDecZone, ite_eq_right (by omega : ¬ (oCs L D + t < oCs L D)),
          ite_eq_left (by omega : oCs L D + t < oCs L D + (L + 1)), hsub,
          ite_eq_left htL, BVal.evalF_cst, htL, ← encCfg_getD (c := c0) (by omega), ← h2L,
          encCfg_stack (c := c0) hDLE hD1 (by omega : L < L + 1),
          show c0.cs.getD (0 : Nat) 0 = c - 1 from hcell0]
        have hnot : ¬ (L < c - 1) := by omega
        rw [decide_eq_false hnot]
      · -- bit `t` ← bit `t+1`
        rw [csDecZone, ite_eq_right (by omega : ¬ (oCs L D + t < oCs L D)),
          ite_eq_left (by omega : oCs L D + t < oCs L D + (L + 1)), hsub,
          ite_eq_right htL]
        show (vars x gs).getD (oCs L D + t + 1) false = encBit L D c0 (oCs L D + t)
        have hidx : oCs L D + t + 1 = oCs L D + (t + 1) := by omega
        have h1 : oCs L D + (0 * (L + 1) + (t + 1)) = oCs L D + (t + 1) := by
          rw [Nat.zero_mul, Nat.zero_add]
        have hltx : oCs L D + (t + 1) < x.length := by omega
        have ht1 : t + 1 < L + 1 := by omega
        rw [hidx, vars_stable x gs _ hltx, rowGetD hrow _, ← h1,
          encCfg_stack (c := decCfg L D x) hcsold hD1 ht1,
          ← encCfg_getD (c := c0) (by omega), ← h2,
          encCfg_stack (c := c0) hDLE hD1 ht, hcell0, hrow0]
        exact decide_congr (lt_pred_iff c t).symm
    · -- celdas j ≥ 1: intactas
      have hj1 : 1 ≤ j := by omega
      have hJ : L + 1 ≤ j * (L + 1) := by
        simpa using Nat.mul_le_mul_right (L + 1) hj1
      rw [csDecZone, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        ite_eq_right (by omega : ¬ (oCs L D + (j * (L + 1) + t) < oCs L D + (L + 1)))]
      show (vars x gs).getD (oCs L D + (j * (L + 1) + t)) false = encBit L D c0 _
      rw [vars_stable x gs _ (by omega), rowGetD hrow _,
        encCfg_stack (c := decCfg L D x) hcsold hjD ht,
        ← encCfg_getD (c := c0) (by omega), encCfg_stack (c := c0) hDLE hjD ht,
        hrest j hj1 hjD]

/-- Desapilado (celda 0 descartada): longitud desplazada, celdas `j ↦ j+1`, y tope en falso
(identidad si la pila ya estaba vacía). -/
def csPopZone (L D : Nat) (i : Nat) : BVal :=
  if i < oCs L D then (if i + 1 < oCs L D then BVal.bit (i + 1) else BVal.cst false)
  else if i + (L + 1) < oRd L D then BVal.bit (i + (L + 1))
  else BVal.cst false

/-- Cota de las referencias de `csPopZone`. -/
theorem csPopZone_bound {L D : Nat} {i B : Nat} (_hi : i < oRd L D) (hB : cfgLen L D ≤ B) :
    (csPopZone L D i).bound < B := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hh := le_cfgLen_oRd L D
  unfold csPopZone
  by_cases h1 : i < oCs L D
  · rw [ite_eq_left h1]
    by_cases h2 : i + 1 < oCs L D
    · rw [ite_eq_left h2]; show i + 1 < B; omega
    · rw [ite_eq_right h2]; exact zb_cst (by omega) _
  · rw [ite_eq_right h1]
    by_cases h3 : i + (L + 1) < oRd L D
    · rw [ite_eq_left h3]; show i + (L + 1) < B; omega
    · rw [ite_eq_right h3]; exact zb_cst (by omega) _

/-- **Valor del desapilado**: si `c0.cs = cs.tail` y `|c0.cs| = |cs| - 1`, la zona del
desapilado da `encCfg c0` en toda la pila. -/
theorem csPopZone_val {L D : Nat} {x : Word} {gs : List Gate} {c0 : Cfg}
    (hrow : rowOK L D x = true)
    (hDLE : c0.cs.length ≤ D)
    (hlen : c0.cs.length = (decCfg L D x).cs.length - 1)
    (hcell : ∀ j, j < D → c0.cs.getD j 0 = (decCfg L D x).cs.getD (j + 1) 0) :
    ∀ i, oCsN L D ≤ i → i < oRd L D →
      (csPopZone L D i).evalF (fun k => (vars x gs).getD k false)
        = encBit L D c0 i := by
  have hlenx : x.length = cfgLen L D := rowOK_length hrow
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hcsold : (decCfg L D x).cs.length ≤ D := (wf_decCfg hrow).2.1
  intro i hi1 hi2
  by_cases hA : i < oCs L D
  · -- campo de longitud: bit `u` ← bit `u+1`
    obtain ⟨u, rfl⟩ : ∃ u, i = oCsN L D + u := ⟨i - oCsN L D, by omega⟩
    rw [csPopZone, ite_eq_left hA]
    by_cases huD : (oCsN L D + u) + 1 < oCs L D
    · rw [ite_eq_left huD]
      show (vars x gs).getD (oCsN L D + u + 1) false = encBit L D c0 (oCsN L D + u)
      have hidx : oCsN L D + u + 1 = oCsN L D + (u + 1) := by omega
      rw [hidx, vars_stable x gs _ (by omega), rowGetD hrow _,
        encCfg_csN (c := decCfg L D x) (i := u + 1) (by omega),
        ← encCfg_getD (c := c0) (by omega), encCfg_csN (c := c0) (i := u) (by omega), hlen]
      exact decide_congr (lt_pred_iff _ _).symm
    · -- tope del campo: `false` (la pila ya estaba vacía)
      rw [ite_eq_right huD, BVal.evalF_cst, ← encCfg_getD (c := c0) (by omega),
        encCfg_csN (c := c0) (i := u) (by omega)]
      have hnot : ¬ (u < c0.cs.length) := by omega
      rw [decide_eq_false hnot]
  · -- celdas
    obtain ⟨q, rfl⟩ : ∃ q, i = oCs L D + q := ⟨i - oCs L D, by omega⟩
    have hq : q < D * (L + 1) := by omega
    obtain ⟨j, hjdef⟩ : ∃ j, j = q / (L + 1) := ⟨q / (L + 1), rfl⟩
    obtain ⟨t, htdef⟩ : ∃ t, t = q % (L + 1) := ⟨q % (L + 1), rfl⟩
    have hqjt : j * (L + 1) + t = q := by
      rw [hjdef, htdef, Nat.mul_comm (q / (L + 1)) (L + 1)]
      exact Nat.div_add_mod q (L + 1)
    have ht : t < L + 1 := by
      rw [htdef]; exact Nat.mod_lt q (by omega)
    have hjD : j < D := by
      rw [hjdef]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
    rw [← hqjt]
    have hsucc : (j + 1) * (L + 1) = j * (L + 1) + (L + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    by_cases hjlast : j + 1 < D
    · -- celda `j` ← celda `j+1`
      have hmulL : (j + 1) * (L + 1) < D * (L + 1) :=
        Nat.mul_lt_mul_of_pos_right hjlast (by omega)
      have htwo : (j + 2) * (L + 1) = j * (L + 1) + (L + 1) + (L + 1) := by
        rw [show j + 1 + 1 = j + 2 from rfl, Nat.add_mul]
        omega
      have hle2 : (j + 2) * (L + 1) ≤ D * (L + 1) :=
        Nat.mul_le_mul_right (L + 1) (by omega)
      rw [csPopZone, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        ite_eq_left (by omega : oCs L D + (j * (L + 1) + t) + (L + 1) < oRd L D)]
      show (vars x gs).getD (oCs L D + (j * (L + 1) + t) + (L + 1)) false
        = encBit L D c0 (oCs L D + (j * (L + 1) + t))
      have hidx : oCs L D + (j * (L + 1) + t) + (L + 1)
          = oCs L D + ((j + 1) * (L + 1) + t) := by omega
      rw [hidx, vars_stable x gs _ (by omega), rowGetD hrow _,
        encCfg_stack (c := decCfg L D x) hcsold (by omega) ht,
        ← encCfg_getD (c := c0) (by omega), encCfg_stack (c := c0) hDLE hjD ht,
        hcell j hjD]
    · -- última celda: `false`
      have hmulL : D * (L + 1) ≤ (j + 1) * (L + 1) :=
        Nat.mul_le_mul_right (L + 1) (by omega)
      rw [csPopZone, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        ite_eq_right (by omega : ¬ (oCs L D + (j * (L + 1) + t) + (L + 1) < oRd L D)),
        BVal.evalF_cst, ← encCfg_getD (c := c0) (by omega),
        encCfg_stack (c := c0) hDLE hjD ht, hcell j hjD]
      have hzero : (decCfg L D x).cs.getD (j + 1) 0 = 0 := by
        apply getD_nat_of_length_le
        omega
      rw [hzero]
      have hnot : ¬ (t < 0) := by omega
      rw [decide_eq_false hnot]

/-! ## 7. El bloque de `loopStep` y la rama -/

/-- Posición de la variable de la condición: `loopCond` como índice de variable. -/
def loopCondPos (L D : Nat) : Nat := oCs L D + 1

/-- Bit `i` del conmutador `if cond then a else b`: constante si `[i<a]` y `[i<b]`
coinciden, copia de la condición o de su negación si difieren. -/
def pcSwGate (a b cp ncp i : Nat) : Gate :=
  if i < a then (if i < b then Gate.const true else Gate.conj cp cp)
  else (if i < b then Gate.conj ncp ncp else Gate.const false)

/-- Las referencias de `pcSwGate` no pasan de `max cp ncp`. -/
theorem pcSwGate_refs_le {a b cp ncp i k : Nat} (hk : k ∈ (pcSwGate a b cp ncp i).refs) :
    k ≤ max cp ncp := by
  unfold pcSwGate at hk
  by_cases h1 : i < a
  · rw [ite_eq_left h1] at hk
    by_cases h2 : i < b
    · rw [ite_eq_left h2] at hk; simp [Gate.refs] at hk
    · rw [ite_eq_right h2] at hk
      simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> omega
  · rw [ite_eq_right h1] at hk
    by_cases h2 : i < b
    · rw [ite_eq_left h2] at hk
      simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> omega
    · rw [ite_eq_right h2] at hk; simp [Gate.refs] at hk

/-- **Valor del conmutador**: `pcSwGate` evalúa a `[i < if cond then a else b]`. -/
theorem pcSwGate_eval {a b cp ncp i : Nat} {v : Nat → Bool} {cond : Bool}
    (hcp : v cp = cond) (hncp : v ncp = !cond) :
    (pcSwGate a b cp ncp i).eval v = decide (i < (if cond then a else b)) := by
  unfold pcSwGate
  by_cases h1 : i < a
  · rw [ite_eq_left h1]
    by_cases h2 : i < b
    · rw [ite_eq_left h2]
      show true = decide (i < (if cond then a else b))
      cases cond with
      | true => exact (decide_eq_true h1).symm
      | false => exact (decide_eq_true h2).symm
    · rw [ite_eq_right h2]
      show (v cp && v cp) = decide (i < (if cond then a else b))
      rw [Bool.and_self, hcp]
      cases cond with
      | true => exact (decide_eq_true h1).symm
      | false => exact (decide_eq_false h2).symm
  · rw [ite_eq_right h1]
    by_cases h2 : i < b
    · rw [ite_eq_left h2]
      show (v ncp && v ncp) = decide (i < (if cond then a else b))
      rw [Bool.and_self, hncp]
      cases cond with
      | true => exact (decide_eq_false h1).symm
      | false => exact (decide_eq_true h2).symm
    · rw [ite_eq_right h2]
      show false = decide (i < (if cond then a else b))
      cases cond with
      | true => exact (decide_eq_false h1).symm
      | false => exact (decide_eq_false h2).symm

/-- Variable del bit `j` de la pila tras el mux de `loopStep`. -/
def loopStepMux (L D B j : Nat) : Nat := B + 1 + 4 * stackZone L D + j

/-- Asignación final de la fila en `loopStep`: contador conmutado, pila del mux, resto
identidad. -/
def loopStepFinal (L D B e bp : Nat) (i : Nat) : Gate :=
  if i < L + 1 then pcSwGate bp e (loopCondPos L D) B i
  else if i < oRd L D then
    Gate.conj (loopStepMux L D B (i - oCsN L D)) (loopStepMux L D B (i - oCsN L D))
  else Gate.conj i i

/-- Bloque de `loopStep`: negación de la condición, decremento, desapilado, mux de la pila y
asignación final. -/
def loopStepBlock (L D B e bp : Nat) : List Gate :=
  [Gate.neg (loopCondPos L D)]
  ++ asgGateList (stackZone L D) (fun j => (csDecZone L D (oCsN L D + j)).gate)
  ++ asgGateList (stackZone L D) (fun j => (csPopZone L D (oCsN L D + j)).gate)
  ++ muxBlock (B + 1 + 2 * stackZone L D) (stackZone L D) (loopCondPos L D) B
       (fun j => B + 1 + j) (fun j => B + 1 + stackZone L D + j)
  ++ asgGateList (cfgLen L D) (loopStepFinal L D B e bp)

theorem loopStepBlock_length (L D B e bp : Nat) :
    (loopStepBlock L D B e bp).length = 1 + 5 * stackZone L D + cfgLen L D := by
  simp only [loopStepBlock, List.length_append, List.length_singleton, asgGateList_length,
    muxBlock_length]
  omega

/-- `stepI` de `loopStep` con la pila vacía: salta a `e`. -/
theorem stepI_loopStep_nil (e bp : Nat) (c : Cfg) (h : c.cs = []) :
    stepI (Instr.loopStep e bp) c = ⟨e, [], c.st⟩ := by
  simp [stepI, istepI, h, packCfg]

/-- `stepI` de `loopStep` con cima `c ≤ 1`: desapila y salta a `e`. -/
theorem stepI_loopStep_exit (e bp : Nat) (c : Cfg) {hd : Nat} {tl : List Nat}
    (h : c.cs = hd :: tl) (hle : hd ≤ 1) :
    stepI (Instr.loopStep e bp) c = ⟨e, tl, c.st⟩ := by
  simp [stepI, istepI, h, packCfg, hle]

/-- `stepI` de `loopStep` con cima `c > 1`: decrementa y salta a `bp`. -/
theorem stepI_loopStep_body (e bp : Nat) (c : Cfg) {hd : Nat} {tl : List Nat}
    (h : c.cs = hd :: tl) (hgt : ¬ hd ≤ 1) :
    stepI (Instr.loopStep e bp) c = ⟨bp, (hd - 1) :: tl, c.st⟩ := by
  simp [stepI, istepI, h, packCfg, hgt]

/-- **Rama `loopStep e bp`**: el bloque `loopStepBlock` calcula bit a bit
`encCfg (stepI (loopStep e bp) (decCfg x))`. -/
theorem branch_loopStep (e bp : Nat) (x : Word) (gs : List Gate) (hgs : GateSpec x gs)
    (L D : Nat) (hrow : rowOK L D x = true) (_he : e ≤ L) (_hbp : bp ≤ L)
    (hL : 1 ≤ L) (hD : 1 ≤ D) :
    GateSpec x (gs ++ loopStepBlock L D (x.length + gs.length) e bp)
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ loopStepBlock L D (x.length + gs.length) e bp)).getD
            (x.length + gs.length + 1 + 5 * stackZone L D + i) false
          = encBit L D (stepI (Instr.loopStep e bp) (decCfg L D x)) i := by
  have hlenx : x.length = cfgLen L D := rowOK_length hrow
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hoff := offsets_lt L D
  have hn : stackZone L D = oRd L D - oCsN L D := rfl
  have hmul : L + 1 ≤ D * (L + 1) := by
    simpa using Nat.mul_le_mul_right (L + 1) hD
  have hcondlt : loopCondPos L D < cfgLen L D := by
    unfold loopCondPos; omega
  obtain ⟨B, hB⟩ : ∃ B : Nat, B = x.length + gs.length := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Cfg, c = decCfg L D x := ⟨_, rfl⟩
  have hwc : WF L D c := by rw [hc]; exact wf_decCfg hrow
  have hcsold : c.cs.length ≤ D := hwc.2.1
  obtain ⟨kk, hkk⟩ : ∃ kk : Nat, kk = c.cs.getD 0 0 := ⟨_, rfl⟩
  obtain ⟨cond, hcond⟩ : ∃ b : Bool, b = decide (1 < kk) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Cfg, σ = stepI (Instr.loopStep e bp) c := ⟨_, rfl⟩
  have hcsx : (decCfg L D x).cs = c.cs := by rw [hc]
  -- el bit de la fila que decide (`β₁` de la celda 0)
  have hrowBit : x.getD (loopCondPos L D) false = cond := by
    have h := loopCond_eval (gs := gs) (cs := c.cs) (c := kk) hrow hD hL (by rw [hc]) hkk.symm
    have hlt : loopCondPos L D < x.length := by omega
    rw [← vars_stable x gs _ hlt]
    rw [show (vars x gs).getD (loopCondPos L D) false
        = (loopCond L D).evalF (fun k => (vars x gs).getD k false) from rfl, h, ← hcond]
  have hrowAny : ∀ bl : List Gate,
      (vars x bl).getD (loopCondPos L D) false = cond := by
    intro bl
    have hlt : loopCondPos L D < x.length := by omega
    rw [vars_stable x bl _ hlt, hrowBit]
  -- descomposición del bloque en cinco tandas
  obtain ⟨N, hN⟩ : ∃ N : List Gate, N = [Gate.neg (loopCondPos L D)] := ⟨_, rfl⟩
  obtain ⟨DZ, hDZ⟩ : ∃ DZ : List Gate,
      DZ = asgGateList (stackZone L D) (fun j => (csDecZone L D (oCsN L D + j)).gate) := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ PZ : List Gate,
      PZ = asgGateList (stackZone L D) (fun j => (csPopZone L D (oCsN L D + j)).gate) := ⟨_, rfl⟩
  obtain ⟨MX, hMX⟩ : ∃ MX : List Gate,
      MX = muxBlock (B + 1 + 2 * stackZone L D) (stackZone L D) (loopCondPos L D) B
        (fun j => B + 1 + j) (fun j => B + 1 + stackZone L D + j) := ⟨_, rfl⟩
  obtain ⟨FN, hFN⟩ : ∃ FN : List Gate,
      FN = asgGateList (cfgLen L D) (loopStepFinal L D B e bp) := ⟨_, rfl⟩
  have hlenN : (gs ++ N).length = gs.length + 1 := by
    rw [List.length_append, hN, List.length_singleton]
  have hlenG2 : ((gs ++ N) ++ DZ).length = gs.length + 1 + stackZone L D := by
    rw [List.length_append, hlenN, hDZ, asgGateList_length]
  have hlenG3 : (((gs ++ N) ++ DZ) ++ PZ).length = gs.length + 1 + 2 * stackZone L D := by
    rw [List.length_append, hlenG2, hPZ, asgGateList_length]; omega
  have hlenG4 : ((((gs ++ N) ++ DZ) ++ PZ) ++ MX).length
      = gs.length + 1 + 5 * stackZone L D := by
    rw [List.length_append, hlenG3, hMX, muxBlock_length]; omega
  -- etapa 0: la negación de la condición
  have hgsN : GateSpec x (gs ++ N) := by
    rw [hN]; exact gateSpec_neg hgs (by omega : loopCondPos L D < x.length + gs.length)
  have hNegVal : (vars x (gs ++ N)).getD B false
      = !((vars x gs).getD (loopCondPos L D) false) := by
    rw [hN]
    have h := getD_vars_append_single_new x gs (Gate.neg (loopCondPos L D))
    rw [show x.length + gs.length = B from by omega] at h
    exact h
  -- etapa 1: la tanda de decremento
  obtain ⟨hgsDZ, hDZval⟩ := by
    have h := asgGateList_spec x (gs ++ N) hgsN (stackZone L D)
      (fun j => (csDecZone L D (oCsN L D + j)).gate)
      (by
        intro j hj k' hk'
        have hbd : (csDecZone L D (oCsN L D + j)).bound < cfgLen L D :=
          csDecZone_bound (by omega) (Nat.le_refl _)
        have hle := BVal.refs_le hk'
        omega)
    rw [← hDZ] at h
    exact h
  have hDZrow : ∀ j, j < stackZone L D →
      (vars x ((gs ++ N) ++ DZ)).getD (B + 1 + j) false
        = (csDecZone L D (oCsN L D + j)).evalF (fun k => (vars x gs).getD k false) := by
    intro j hj
    have h := hDZval j hj
    rw [show x.length + (gs ++ N).length + j = B + 1 + j from by omega] at h
    rw [h, BVal.evalF_gate]
    apply BVal.evalF_congr
    intro k hk
    have hbd : (csDecZone L D (oCsN L D + j)).bound < cfgLen L D :=
      csDecZone_bound (by omega) (Nat.le_refl _)
    have hkx : k < x.length := by omega
    rw [vars_stable x (gs ++ N) k (by omega), vars_stable x gs k hkx]
  have hlenP : x.length + ((gs ++ N) ++ DZ).length = B + 1 + stackZone L D := by
    rw [hlenG2]; omega
  -- etapa 2: la tanda de desapilado
  obtain ⟨hgsPZ, hPZval⟩ := by
    have h := asgGateList_spec x ((gs ++ N) ++ DZ) hgsDZ (stackZone L D)
      (fun j => (csPopZone L D (oCsN L D + j)).gate)
      (by
        intro j hj k' hk'
        have hbd : (csPopZone L D (oCsN L D + j)).bound < cfgLen L D :=
          csPopZone_bound (by omega) (Nat.le_refl _)
        have hle := BVal.refs_le hk'
        omega)
    rw [← hPZ] at h
    exact h
  have hPZrow : ∀ j, j < stackZone L D →
      (vars x (((gs ++ N) ++ DZ) ++ PZ)).getD (B + 1 + stackZone L D + j) false
        = (csPopZone L D (oCsN L D + j)).evalF (fun k => (vars x gs).getD k false) := by
    intro j hj
    have h := hPZval j hj
    rw [show x.length + ((gs ++ N) ++ DZ).length + j
        = B + 1 + stackZone L D + j from by omega] at h
    rw [h, BVal.evalF_gate]
    apply BVal.evalF_congr
    intro k hk
    have hbd : (csPopZone L D (oCsN L D + j)).bound < cfgLen L D :=
      csPopZone_bound (by omega) (Nat.le_refl _)
    have hkx : k < x.length := by omega
    rw [vars_stable x ((gs ++ N) ++ DZ) k (by omega), vars_stable x gs k hkx]
  -- etapa 3: el mux de la pila
  obtain ⟨hgsMX, hMuxVal⟩ := by
    have h := muxBlock_val x (((gs ++ N) ++ DZ) ++ PZ) hgsPZ (stackZone L D)
      (loopCondPos L D) B (fun j => B + 1 + j) (fun j => B + 1 + stackZone L D + j)
      (by
        intro j hj k' hk'
        simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with hk' | hk' <;> omega)
      (by
        intro j hj k' hk'
        simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with hk' | hk' <;> omega)
    rw [show x.length + (((gs ++ N) ++ DZ) ++ PZ).length
        = B + 1 + 2 * stackZone L D from by rw [hlenG3]; omega, ← hMX] at h
    exact h
  have hMuxVal' : ∀ j, j < stackZone L D →
      (vars x ((((gs ++ N) ++ DZ) ++ PZ) ++ MX)).getD (loopStepMux L D B j) false
        = (((vars x (((gs ++ N) ++ DZ) ++ PZ)).getD (loopCondPos L D) false
            && (vars x (((gs ++ N) ++ DZ) ++ PZ)).getD (B + 1 + j) false)
          || ((vars x (((gs ++ N) ++ DZ) ++ PZ)).getD B false
            && (vars x (((gs ++ N) ++ DZ) ++ PZ)).getD (B + 1 + stackZone L D + j) false)) := by
    intro j hj
    have h := hMuxVal j hj
    rw [show B + 1 + 2 * stackZone L D + 2 * stackZone L D + j = loopStepMux L D B j from by
      unfold loopStepMux; omega] at h
    exact h
  have hMuxVal'' : ∀ j, j < stackZone L D →
      (vars x ((((gs ++ N) ++ DZ) ++ PZ) ++ MX)).getD (loopStepMux L D B j) false
        = ((cond && (csDecZone L D (oCsN L D + j)).evalF
              (fun k => (vars x gs).getD k false))
            || ((!cond) && (csPopZone L D (oCsN L D + j)).evalF
              (fun k => (vars x gs).getD k false))) := by
    intro j hj
    rw [hMuxVal' j hj]
    have hkN : (vars x (((gs ++ N) ++ DZ) ++ PZ)).getD (loopCondPos L D) false = cond := by
      have hlt : loopCondPos L D < (vars x ((gs ++ N) ++ DZ)).length := by rw [vars_length]; omega
      rw [vars_append_getD x ((gs ++ N) ++ DZ) PZ (loopCondPos L D) hlt]
      have hlt2 : loopCondPos L D < (vars x (gs ++ N)).length := by rw [vars_length]; omega
      rw [vars_append_getD x (gs ++ N) DZ (loopCondPos L D) hlt2]
      exact hrowAny (gs ++ N)
    have hnegv : (vars x (((gs ++ N) ++ DZ) ++ PZ)).getD B false = !cond := by
      have hlt : B < (vars x ((gs ++ N) ++ DZ)).length := by rw [vars_length]; omega
      rw [vars_append_getD x ((gs ++ N) ++ DZ) PZ B hlt]
      have hlt2 : B < (vars x (gs ++ N)).length := by rw [vars_length]; omega
      rw [vars_append_getD x (gs ++ N) DZ B hlt2, hNegVal, hrowAny gs]
    have hDZ' : (vars x (((gs ++ N) ++ DZ) ++ PZ)).getD (B + 1 + j) false
        = (csDecZone L D (oCsN L D + j)).evalF (fun k => (vars x gs).getD k false) := by
      have hltj : B + 1 + j < (vars x ((gs ++ N) ++ DZ)).length := by rw [vars_length]; omega
      rw [vars_append_getD x ((gs ++ N) ++ DZ) PZ (B + 1 + j) hltj]
      exact hDZrow j hj
    rw [hkN, hnegv, hDZ', hPZrow j hj]
  -- valores conservados tras el mux
  have hNegVal4 : (vars x ((((gs ++ N) ++ DZ) ++ PZ) ++ MX)).getD B false = !cond := by
    have hlt : B < (vars x (((gs ++ N) ++ DZ) ++ PZ)).length := by rw [vars_length]; omega
    rw [vars_append_getD x (((gs ++ N) ++ DZ) ++ PZ) MX B hlt]
    have hlt2 : B < (vars x ((gs ++ N) ++ DZ)).length := by rw [vars_length]; omega
    rw [vars_append_getD x ((gs ++ N) ++ DZ) PZ B hlt2]
    have hlt3 : B < (vars x (gs ++ N)).length := by rw [vars_length]; omega
    rw [vars_append_getD x (gs ++ N) DZ B hlt3, hNegVal, hrowAny gs]
  have hlen5 : x.length + ((((gs ++ N) ++ DZ) ++ PZ) ++ MX).length
      = B + 1 + 5 * stackZone L D := by
    rw [hlenG4]; omega
  -- etapa 4: la asignación final
  have hfitFN : ∀ i, i < cfgLen L D →
      ∀ k', k' ∈ (loopStepFinal L D B e bp i).refs →
        k' < x.length + ((((gs ++ N) ++ DZ) ++ PZ) ++ MX).length := by
    intro i hi k' hk'
    rw [hlen5]
    unfold loopStepFinal at hk'
    by_cases h1 : i < L + 1
    · rw [ite_eq_left h1] at hk'
      have hle := pcSwGate_refs_le hk'
      omega
    · rw [ite_eq_right h1] at hk'
      by_cases h2 : i < oRd L D
      · rw [ite_eq_left h2] at hk'
        simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with rfl | rfl <;> (unfold loopStepMux; omega)
      · rw [ite_eq_right h2] at hk'
        simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with rfl | rfl <;> omega
  obtain ⟨hgsFN, hFNval⟩ := by
    have h := asgGateList_spec x ((((gs ++ N) ++ DZ) ++ PZ) ++ MX) hgsMX (cfgLen L D)
      (loopStepFinal L D B e bp) hfitFN
    rw [← hFN] at h
    exact h
  have hEq : gs ++ loopStepBlock L D (x.length + gs.length) e bp
      = ((((gs ++ N) ++ DZ) ++ PZ) ++ MX) ++ FN := by
    simp only [loopStepBlock, ← hB, ← hN, ← hDZ, ← hPZ, ← hMX, ← hFN, List.append_assoc]
  have hpcσ : σ.pc = (if cond then bp else e) := by
    cases hcs : c.cs with
    | nil =>
        have hk0 : kk = 0 := by rw [hkk, hcs]; rfl
        have hcf : cond = false := by rw [hcond, hk0]; exact decide_eq_false (by omega)
        rw [hσ, stepI_loopStep_nil e bp c hcs, hcf]
        rfl
    | cons hd tl =>
        by_cases hle : hd ≤ 1
        · have hk : kk = hd := by rw [hkk, hcs]; rfl
          have hcf : cond = false := by rw [hcond, hk]; exact decide_eq_false (by omega)
          rw [hσ, stepI_loopStep_exit e bp c hcs hle, hcf]
          rfl
        · have hk : kk = hd := by rw [hkk, hcs]; rfl
          have hct : cond = true := by rw [hcond, hk]; exact decide_eq_true (by omega)
          rw [hσ, stepI_loopStep_body e bp c hcs hle, hct]
          rfl
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hEq]; exact hgsFN
  · rw [hEq]
    have hidx : x.length + gs.length + 1 + 5 * stackZone L D + i
        = x.length + ((((gs ++ N) ++ DZ) ++ PZ) ++ MX).length + i := by omega
    rw [hidx, hFNval i hi]
    rw [show encBit L D (stepI (Instr.loopStep e bp) (decCfg L D x)) i
        = encBit L D σ i from by rw [hσ, hc]]
    by_cases h1 : i < L + 1
    · -- campo del contador
      rw [loopStepFinal, ite_eq_left h1]
      have hbits : ∀ j, j < L + 1 →
          (vars x ((((gs ++ N) ++ DZ) ++ PZ) ++ MX)).getD j false
            = decide (j < c.pc) := by
        intro j hj
        have hlt : j < x.length := by omega
        rw [vars_stable x _ j (by omega), rowGetD hrow j, ← hc, encCfg_pc (c := c) hj]
      have hcpv : (vars x ((((gs ++ N) ++ DZ) ++ PZ) ++ MX)).getD (loopCondPos L D) false
          = cond := by
        have hlt : loopCondPos L D < x.length := by omega
        rw [vars_stable x _ _ (by omega), hrowBit]
      have hncpv : (vars x ((((gs ++ N) ++ DZ) ++ PZ) ++ MX)).getD B false = !cond := by
        have hlt : B < (vars x (((gs ++ N) ++ DZ) ++ PZ)).length := by rw [vars_length]; omega
        rw [vars_append_getD x (((gs ++ N) ++ DZ) ++ PZ) MX B hlt]
        have hlt2 : B < (vars x ((gs ++ N) ++ DZ)).length := by rw [vars_length]; omega
        rw [vars_append_getD x ((gs ++ N) ++ DZ) PZ B hlt2]
        have hlt3 : B < (vars x (gs ++ N)).length := by rw [vars_length]; omega
        rw [vars_append_getD x (gs ++ N) DZ B hlt3, hNegVal, hrowAny gs]
      rw [pcSwGate_eval (a := bp) (b := e) (cp := loopCondPos L D) (ncp := B)
        (cond := cond) hcpv hncpv]
      rw [← encCfg_getD (c := σ) (by omega), encCfg_pc (c := σ) h1]
      rw [← hpcσ]
    · rw [loopStepFinal, ite_eq_right h1]
      -- (rama de la pila / resto; la condición `cond` decide en cada caso)
      by_cases h2 : i < oRd L D
      · -- zona de la pila: el mux
        rw [ite_eq_left h2]
        simp only [Gate.eval]
        obtain ⟨j, hj⟩ : ∃ j, j = i - oCsN L D := ⟨_, rfl⟩
        have hjs : j < stackZone L D := by omega
        have hjc : oCsN L D + j = i := by omega
        rw [← hj, Bool.and_self, hMuxVal'' j hjs, ← hjc]
        cases hcs : c.cs with
        | nil =>
            have hσnil : σ = ⟨e, [], c.st⟩ := by
              rw [hσ]; exact stepI_loopStep_nil e bp c hcs
            have hscs : σ.cs = [] := by rw [hσnil]
            have hk0 : kk = 0 := by rw [hkk, hcs]; rfl
            have hcf : cond = false := by
              rw [hcond, hk0]; exact decide_eq_false (by omega)
            rw [hcf, show (!false : Bool) = true from rfl, Bool.false_and, Bool.true_and,
              Bool.false_or]
            refine csPopZone_val (c0 := σ) hrow ?_ ?_ ?_ (oCsN L D + j) (by omega)
              (by omega : oCsN L D + j < oRd L D)
            · rw [hscs]; exact Nat.zero_le _
            · rw [hscs, hcsx, hcs]; simp
            · intro j2 hj2
              rw [hscs, hcsx, hcs]; simp
        | cons hd tl =>
            by_cases hle : hd ≤ 1
            · -- desapila: `c0.cs = tl`
              have hσexit : σ = ⟨e, tl, c.st⟩ := by
                rw [hσ]; exact stepI_loopStep_exit e bp c hcs hle
              have hscs : σ.cs = tl := by rw [hσexit]
              have hk : kk = hd := by rw [hkk, hcs]; rfl
              have hcf : cond = false := by
                rw [hcond, hk]; exact decide_eq_false (by omega)
              rw [hcf, show (!false : Bool) = true from rfl, Bool.false_and, Bool.true_and,
                Bool.false_or]
              refine csPopZone_val (c0 := σ) hrow ?_ ?_ ?_ (oCsN L D + j) (by omega)
                (by omega : oCsN L D + j < oRd L D)
              · rw [hscs]
                have hcur : tl.length + 1 = c.cs.length := by rw [hcs]; simp
                omega
              · rw [hscs, hcsx, hcs]; simp
              · intro j2 hj2
                rw [hscs, hcsx, hcs]
                cases j2 with
                | zero => rfl
                | succ m => rfl
            · -- decrementa: `c0.cs = (hd - 1) :: tl`
              have hσbody : σ = ⟨bp, (hd - 1) :: tl, c.st⟩ := by
                rw [hσ]; exact stepI_loopStep_body e bp c hcs hle
              have hscs : σ.cs = (hd - 1) :: tl := by rw [hσbody]
              have hk : kk = hd := by rw [hkk, hcs]; rfl
              have hct : cond = true := by
                rw [hcond, hk]; exact decide_eq_true (by omega)
              rw [hct, show (!true : Bool) = false from rfl, Bool.true_and, Bool.false_and,
                Bool.or_false]
              refine csDecZone_val (c0 := σ) (c := kk) hrow hD ?_ ?_ ?_ ?_ ?_ ?_
                (oCsN L D + j) (by omega) (by omega : oCsN L D + j < oRd L D)
              · rw [hscs]
                simp only [List.length_cons]
                have hcur : tl.length + 1 = c.cs.length := by rw [hcs]; simp
                rw [hcur]; exact hcsold
              · rw [hscs, hcsx, hcs]; simp
              · rw [hscs, hkk, hcs]; rfl
              · rw [hkk, hcsx, hcs]
              · rw [hkk, hcs]; exact hwc.2.2.1 hd (by rw [hcs]; simp)
              · intro j2 hj1 hjD
                rw [hscs, hcsx, hcs]
                cases j2 with
                | zero => omega
                | succ m => rfl
      · -- resto de la fila: copia
        rw [ite_eq_right h2]
        show ((vars x ((((gs ++ N) ++ DZ) ++ PZ) ++ MX)).getD i false
            && (vars x ((((gs ++ N) ++ DZ) ++ PZ) ++ MX)).getD i false) = encBit L D σ i
        rw [Bool.and_self, vars_stable x _ i (by omega)]
        have hstσ : σ.st = c.st := by
          rw [hσ]; cases h : c.cs with
          | nil => rw [stepI_loopStep_nil e bp c h]
          | cons hd tl =>
              by_cases hle : hd ≤ 1
              · rw [stepI_loopStep_exit e bp c h hle]
              · rw [stepI_loopStep_body e bp c h hle]
        have hzst : σ.st = (decCfg L D x).st := by rw [hstσ, ← hc]
        have hzone := zone_st (gs := gs) (c0 := σ) hrow hzst hi (by omega : oRd L D ≤ i)
        rw [show (BVal.bit i).evalF (fun k' => (vars x gs).getD k' false)
            = (vars x gs).getD i false from rfl] at hzone
        rw [encCfg_getD (c := σ) hi] at hzone
        rw [← vars_stable x gs i (by omega)]
        exact hzone

/-! ## 8. No vacuidad: instancias sobre la fila de juguete -/

/-- **Instancia de `branch_enterB`** (`Bound.auxLen`, `L = 2`, `D = 2`): con
`aux = [false, true]` el valor del `Bound` es `2 ≠ 0`, así que `enterB` **apila**
(`cs = [2] ↦ [2, 2]`): el bit `1` del campo de longitud (`oCsN + 1`) pasa a `true`. -/
example : (vars (encCfg 2 2 exCfg)
      (([] : List Gate) ++ enterBBlock 2 2
        ((encCfg 2 2 exCfg).length + ([] : List Gate).length)
        (boundOff 2 2 Bound.auxLen) 0)).getD
      ((encCfg 2 2 exCfg).length + ([] : List Gate).length + 1 + 4 * stackZone 2 2
        + (oCsN 2 2 + 1)) false = true := by
  have hw : WF 2 2 exCfg := by
    refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
    intro k hk
    simp only [exCfg, List.mem_singleton] at hk
    omega
  have hrow : rowOK 2 2 (encCfg 2 2 exCfg) = true := rowOK_enc hw
  have h := (branch_enterB Bound.auxLen 0 (encCfg 2 2 exCfg) [] (gateSpec_nil _) 2 2 hrow
    (by decide) (by decide)).2 (oCsN 2 2 + 1) (by decide : oCsN 2 2 + 1 < cfgLen 2 2)
  rw [h, ← encCfg_getD (c := stepI (Instr.enterB Bound.auxLen 0)
      (decCfg 2 2 (encCfg 2 2 exCfg))) (by decide : oCsN 2 2 + 1 < cfgLen 2 2),
    encCfg_csN (c := stepI (Instr.enterB Bound.auxLen 0) (decCfg 2 2 (encCfg 2 2 exCfg)))
      (i := 1) (by decide : (1 : Nat) < 2 + 1), decCfg_enc hw]
  decide

/-- **Instancia de `branch_loopStep`** (`L = 2`, `D = 2`): con `cs = [2]` la cima es `> 1`,
así que `loopStep` **decrementa** y salta al cuerpo `bp = 0`: la celda 0 pasa de `[1,1]` a
`[1,0]` y su segundo bit (`oCs + 1`) pasa a `false`. -/
example : (vars (encCfg 2 2 exCfg)
      (([] : List Gate) ++ loopStepBlock 2 2
        ((encCfg 2 2 exCfg).length + ([] : List Gate).length) 0 0)).getD
      ((encCfg 2 2 exCfg).length + ([] : List Gate).length + 1 + 5 * stackZone 2 2
        + (oCs 2 2 + 1)) false = false := by
  have hw : WF 2 2 exCfg := by
    refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
    intro k hk
    simp only [exCfg, List.mem_singleton] at hk
    omega
  have hrow : rowOK 2 2 (encCfg 2 2 exCfg) = true := rowOK_enc hw
  have h := (branch_loopStep 0 0 (encCfg 2 2 exCfg) [] (gateSpec_nil _) 2 2 hrow
    (by decide) (by decide) (by decide) (by decide)).2 (oCs 2 2 + 1)
    (by decide : oCs 2 2 + 1 < cfgLen 2 2)
  rw [h, ← encCfg_getD (c := stepI (Instr.loopStep 0 0) (decCfg 2 2 (encCfg 2 2 exCfg)))
      (by decide : oCs 2 2 + 1 < cfgLen 2 2),
    show oCs 2 2 + 1 = oCs 2 2 + (0 * (2 + 1) + 1) from by decide,
    encCfg_stack (c := stepI (Instr.loopStep 0 0) (decCfg 2 2 (encCfg 2 2 exCfg)))
      (by decide) (by decide) (by decide), decCfg_enc hw]
  decide

/-! ## 9. El condensado `readEnd` de `br`: `|input| ≤ read`

`Cond.readEnd` es `decide (|input| ≤ read)`, es decir la **negación** del bit `read` del campo
de longitud de `input` (`bit_read = [read < |input|]`). Ese bit es la salida del mux
`muxGates` con selectores en el campo de `read` y datos en el campo de `input`. -/

/-- Variable de la salida del mux de `readEnd` (base `B = x.length + gs.length`). -/
def endMuxVar (L B : Nat) : Nat := B + (4 * (L + 1) - 2)

/-- Variable de la negación de la salida del mux: **es** la condición `readEnd`. -/
def endCondVar (L B : Nat) : Nat := B + (4 * (L + 1) - 1)

/-- Bloque del condensado `readEnd`: el mux que lee el bit `read` del campo de longitud de
`input`, su negación (la condición) y el bloque de la rama `br`. -/
def brEndBlock (L D e B : Nat) : List Gate :=
  muxGates B (L + 1) (oRd L D) (oInp L D)
  ++ brBlockList L D e (endCondVar L B) (endMuxVar L B) (endMuxVar L B)

theorem brEndBlock_length (L D e B : Nat) (hL : 1 ≤ L) :
    (brEndBlock L D e B).length = 4 * (L + 1) - 1 + (cfgLen L D + 1) := by
  unfold brEndBlock
  rw [List.length_append, muxGates_length B (L + 1) (oRd L D) (oInp L D) (by omega),
    brBlockList_length]

/-- **Rama `br readEnd e`**: el bit `i` de la fila siguiente queda en la variable
`x.length + gs.length + (4 * (L+1) - 1) + 1 + i`. -/
theorem branch_br_readEnd (x : Word) (gs : List Gate) (hgs : GateSpec x gs) (L D : Nat)
    (hrow : rowOK L D x = true) (e : Nat) (he : e ≤ L) (hL : 1 ≤ L) :
    GateSpec x (gs ++ brEndBlock L D e (x.length + gs.length))
    ∧ ∀ i, (hi : i < cfgLen L D) →
        (vars x (gs ++ brEndBlock L D e (x.length + gs.length))).getD
            (x.length + gs.length + (4 * (L + 1) - 1) + 1 + i) false
          = encBit L D (stepI (Instr.br Cond.readEnd e) (decCfg L D x)) i := by
  have hlenx : x.length = cfgLen L D := rowOK_length hrow
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := off_eqs L D
  have hoff := offsets_lt L D
  obtain ⟨_, _, _, _, _, hrd1, hrd2, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    form_of_sat (rowOK_sat hrow)
  obtain ⟨MX, hMX⟩ : ∃ MX : List Gate,
      MX = muxGates (x.length + gs.length) (L + 1) (oRd L D) (oInp L D) := ⟨_, rfl⟩
  -- el mux: bien formado y con valor `read < |input|`
  have hm := muxGates_val x gs hgs.2 (L + 1) (oRd L D) (oInp L D) (x.length + gs.length) rfl
    (by omega : oRd L D < x.length + gs.length)
    (by omega : oRd L D + (L + 1) ≤ x.length)
    (by omega : oInp L D + (L + 1) ≤ x.length)
    hrd1 hrd2 (by omega : 1 ≤ L + 1)
  have hwf : GateWFList x (gs ++ MX) := by rw [hMX]; exact hm.1
  have hsp : GateSpec x (gs ++ MX) := ⟨gateOK_of_wfList x _ hwf, hwf⟩
  have hmlen : x.length + (gs ++ MX).length = endCondVar L (x.length + gs.length) := by
    rw [List.length_append, hMX,
      muxGates_length (x.length + gs.length) (L + 1) (oRd L D) (oInp L D) (by omega)]
    unfold endCondVar; omega
  have hcondLe : endCondVar L (x.length + gs.length) = x.length + (gs ++ MX).length := hmlen.symm
  have hmuxval : (vars x (gs ++ MX)).getD (endMuxVar L (x.length + gs.length)) false
      = decide ((decCfg L D x).st.read < (decCfg L D x).st.input.length) := by
    have h2 : (vars x (gs ++ MX)).getD (endMuxVar L (x.length + gs.length)) false
        = x.getD (oInp L D + decUnaryAt (L + 1) (oRd L D) x) false := by
      rw [hMX]; exact hm.2
    have hle : decUnaryAt (L + 1) (oRd L D) x ≤ L :=
      decUnaryAt_le_of_top (off := oRd L D) (v := x) (by omega : 1 ≤ L + 1) hrd1 hrd2
    rw [h2, rowGetD hrow _, encCfg_inp_len (c := decCfg L D x)
      (i := decUnaryAt (L + 1) (oRd L D) x) (by omega)]
    rfl
  -- la condición es la negación de ese bit
  have hEval : Cond.eval Cond.readEnd (decCfg L D x).st
      = !decide ((decCfg L D x).st.read < (decCfg L D x).st.input.length) := by
    show decide ((decCfg L D x).st.input.length ≤ (decCfg L D x).st.read) = _
    exact decide_congr (by omega : (decCfg L D x).st.input.length ≤ (decCfg L D x).st.read
      ↔ ¬ ((decCfg L D x).st.read < (decCfg L D x).st.input.length))
  -- valores de la condición y de su negación tras añadir `[neg (endMuxVar)]`
  have hnegEval : (Gate.neg (endMuxVar L (x.length + gs.length))).eval
      (fun i => (vars x (gs ++ MX)).getD i false)
      = !((vars x (gs ++ MX)).getD (endMuxVar L (x.length + gs.length)) false) := rfl
  have hv1 : (vars x ((gs ++ MX) ++ [Gate.neg (endMuxVar L (x.length + gs.length))])).getD
        (endCondVar L (x.length + gs.length)) false
      = Cond.eval Cond.readEnd (decCfg L D x).st := by
    rw [hcondLe, getD_vars_append_single_new x (gs ++ MX)
      (Gate.neg (endMuxVar L (x.length + gs.length))), hnegEval, hmuxval, hEval]
  have hv2 : (vars x ((gs ++ MX) ++ [Gate.neg (endMuxVar L (x.length + gs.length))])).getD
        (endMuxVar L (x.length + gs.length)) false
      = !(Cond.eval Cond.readEnd (decCfg L D x).st) := by
    have hlt : endMuxVar L (x.length + gs.length) < x.length + (gs ++ MX).length := by
      rw [hmlen]; unfold endMuxVar endCondVar; omega
    rw [getD_vars_append_single x (gs ++ MX)
      (Gate.neg (endMuxVar L (x.length + gs.length))) hlt, hmuxval, hEval]
    simp
  -- la rama `br` sobre ese bloque
  have hcpv : endMuxVar L (x.length + gs.length) < x.length + (gs ++ MX).length := by
    rw [hmlen]; unfold endMuxVar endCondVar; omega
  have hcore := branch_br_core x (gs ++ MX) hsp L D hrow Cond.readEnd e he
    (endMuxVar L (x.length + gs.length)) (endCondVar L (x.length + gs.length))
    (endMuxVar L (x.length + gs.length))
    hcpv
    (Nat.le_of_eq hmlen.symm)
    (Nat.le_of_lt hcpv)
    hv1 hv2
  have hEq : gs ++ brEndBlock L D e (x.length + gs.length)
      = (gs ++ MX) ++ brBlockList L D e (endCondVar L (x.length + gs.length))
          (endMuxVar L (x.length + gs.length)) (endMuxVar L (x.length + gs.length)) := by
    rw [brEndBlock, ← hMX, List.append_assoc]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hEq]; exact hcore.1
  · rw [hEq]
    have hidx : x.length + gs.length + (4 * (L + 1) - 1) + 1 + i
        = x.length + (gs ++ MX).length + 1 + i := by
      rw [hmlen]; unfold endCondVar; omega
    rw [hidx]; exact hcore.2 i hi

/-- **Instancia de `branch_br_readEnd`** (`L = 2`, `D = 1`): en la fila de juguete
`|input| = 1` y `read = 1`, así que `readEnd` es cierto y el contador pasa a `pc+1 = 2`
(bit `0` = `true`). -/
example : (vars (encCfg 2 1 exCfg)
      (([] : List Gate) ++ brEndBlock 2 1 0
        ((encCfg 2 1 exCfg).length + ([] : List Gate).length))).getD
      ((encCfg 2 1 exCfg).length + ([] : List Gate).length + (4 * (2 + 1) - 1) + 1 + 0)
        false = true := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have h := (branch_br_readEnd (encCfg 2 1 exCfg) [] (gateSpec_nil _) 2 1 hrow 0
    (by decide) (by decide)).2 0 (by decide : (0 : Nat) < cfgLen 2 1)
  rw [h, ← encCfg_getD (c := stepI (Instr.br Cond.readEnd 0)
      (decCfg 2 1 (encCfg 2 1 exCfg))) (by decide : (0 : Nat) < cfgLen 2 1),
    encCfg_pc (c := stepI (Instr.br Cond.readEnd 0) (decCfg 2 1 (encCfg 2 1 exCfg)))
      (i := 0) (by decide : (0 : Nat) < 2 + 1), decCfg_enc exCfg_wf]
  decide

end Riveros.Cx
