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
3. **`muxBlock` / `muxBlock_length` / `muxBlock_val`**: el mux de la pila en tres tandas
   (el que abre esta sección es su valor).
4. **`muxRes` / `enterBFinal` / `enterBBlock` / `enterBBlock_length`**: el bloque completo,
   de `1 + 4 · stackZone + cfgLen` puertas.
5. **`branch_enterB`**: la rama. El bit `i` de la fila siguiente queda en la variable
   `x.length + gs.length + 1 + 4 · stackZone + i`.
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

/-! ## 6. No vacuidad: instancia sobre la fila de juguete -/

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

end Riveros.Cx
