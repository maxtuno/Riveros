import Riveros.Mux

/-!
# P14.4 (etapa 4b-3) — El despacho: ensamblar las ramas por instrucción

`istep` lee la instrucción en `code pc`. A nivel de circuito, la fila siguiente se
obtiene así:

1. un bloque de puertas por cada instrucción candidata `j`, con su variable de salida
   `f j` (una por campo de la fila: la rama `j` calcula el valor del campo si la
   instrucción fuera `code j`);
2. el **despacho**: la OR sobre `j` de `isPc j ∧ (salida de la rama j)`.

Como `isPc` es uno-caliente (`unary_val_iff`), esa OR devuelve exactamente la salida de
la rama `pc`. Este módulo construye el combinador y lo demuestra:

- `dtermGates B m f`: los `m` términos `sel_j ∧ f j`;
- **`dtermGates_val`**: el término `j` vale `isUnary off j x ∧ (vars x gs)_{f j}`;
- `dispatchGates B m off f` = selectores + términos + cadena OR (**`4m-1` puertas**);
- **`dispatchGates_val`**: la salida (variable `B + 4m - 2`) vale
  `(vars x gs)_{f (decUnaryAt m off x)}` — la salida de la rama `pc`;
- **`isPc_onehot`** y **`dispatch_row`**: la misma afirmación leída sobre la fila
  (`rowOK`), con el campo `pc` como selector.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## 1. Términos `sel_j ∧ f j` -/

/-- Puertas de los términos del despacho: `conj (sel_j) (f j)`. -/
def dtermGates (B m : Nat) (f : Nat → Nat) : List Gate :=
  (List.range m).map (fun j => Gate.conj (B + selIdx m j) (f j))

theorem dtermGates_length (B m : Nat) (f : Nat → Nat) : (dtermGates B m f).length = m := by
  simp [dtermGates]

theorem dtermGates_getElem?_eq (B m : Nat) (f : Nat → Nat) {j : Nat} (hj : j < m) :
    (dtermGates B m f)[j]? = some (Gate.conj (B + selIdx m j) (f j)) := by
  rw [show dtermGates B m f
      = (List.range m).map (fun j => Gate.conj (B + selIdx m j) (f j)) from rfl]
  simp [List.getElem?_range hj]

theorem dtermGates_getElem (B m : Nat) (f : Nat → Nat) {j : Nat} (hj : j < m)
    (h : j < (dtermGates B m f).length) :
    (dtermGates B m f)[j]'h = Gate.conj (B + selIdx m j) (f j) := by
  have h1 := dtermGates_getElem?_eq B m f hj
  rw [List.getElem?_eq_getElem h] at h1
  exact Option.some.inj h1

/-- Buena formación de los términos. -/
theorem dtermGates_wf (x : Word) (gs : List Gate) (m off B : Nat) (f : Nat → Nat)
    (hB : B = x.length + gs.length)
    (hsel : GateWFList x (gs ++ selGates B m off))
    (hf : ∀ j, j < m → f j < B + (2 * m - 1)) :
    GateWFList x (gs ++ selGates B m off ++ dtermGates B m f) := by
  refine gateWFList_append x hsel ?_
  intro k hk i hi
  have hk' : k < m := by rwa [dtermGates_length] at hk
  have hget := dtermGates_getElem B m f hk' hk
  rw [hget] at hi
  simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hi
  have hlen : x.length + (gs ++ selGates B m off).length = B + (2 * m - 1) := by
    rw [List.length_append, selGates_length, hB]; omega
  rw [hlen]
  rcases hi with rfl | rfl
  · have := selIdx_lt m k hk'; omega
  · have := hf k hk'; omega

/-- **Valor de los términos del despacho**: `B + (2m-1) + j` vale
`isUnary off j x ∧ (vars x gs)_{f j}`. -/
theorem dtermGates_val (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (m off B : Nat) (f : Nat → Nat) (hB : B = x.length + gs.length) (hoff : off < B)
    (hrm : off + m ≤ x.length) (hf : ∀ j, j < m → f j < B) :
    ∀ j, j < m →
      (vars x (gs ++ selGates B m off ++ dtermGates B m f)).getD (B + (2 * m - 1) + j) false
        = (isUnary off j x && (vars x gs).getD (f j) false) := by
  intro j hj
  have hsel := selGates_wf x gs hgs m off B hB hoff
  have hwf : GateWFList x (gs ++ selGates B m off ++ dtermGates B m f) := by
    refine dtermGates_wf x gs m off B f hB hsel ?_
    intro k hk
    have := hf k hk
    omega
  have hk : j < (dtermGates B m f).length := by rw [dtermGates_length]; exact hj
  have hidx : B + (2 * m - 1) + j = x.length + (gs ++ selGates B m off).length + j := by
    rw [List.length_append, selGates_length]; omega
  rw [hidx, block_val hwf hk, dtermGates_getElem B m f hj hk]
  show ((vars x (gs ++ selGates B m off ++ dtermGates B m f)).getD (B + selIdx m j) false
      && (vars x (gs ++ selGates B m off ++ dtermGates B m f)).getD (f j) false) = _
  have hlen2 : (vars x (gs ++ selGates B m off)).length = B + (2 * m - 1) := by
    rw [vars_length, List.length_append, selGates_length, hB]
    omega
  have hlt1 : B + selIdx m j < (vars x (gs ++ selGates B m off)).length := by
    rw [hlen2]; have := selIdx_lt m j hj; omega
  have hlt2 : f j < (vars x (gs ++ selGates B m off)).length := by
    rw [hlen2]; have := hf j hj; omega
  rw [getD_vars_append_blk x (gs ++ selGates B m off) (dtermGates B m f) hlt1,
    getD_vars_append_blk x (gs ++ selGates B m off) (dtermGates B m f) hlt2]
  rw [selGates_val x gs hgs m off B hB hoff hrm j hj]
  rw [getD_vars_append_blk x gs (selGates B m off) (by rw [vars_length, ← hB]; exact hf j hj)]

/-! ## 2. El bloque de despacho -/

/-- Bloque de despacho: selectores, términos y cadena OR. La salida es la variable
`B + 4m - 2`. -/
def dispatchGates (B m off : Nat) (f : Nat → Nat) : List Gate :=
  selGates B m off ++ dtermGates B m f
    ++ orChain (B + (3 * m - 1)) (B + (2 * m - 1)) (termVars B m)

theorem dispatchGates_length (B m off : Nat) (f : Nat → Nat) (hm : 1 ≤ m) :
    (dispatchGates B m off f).length = 4 * m - 1 := by
  unfold dispatchGates
  rw [List.length_append, List.length_append, selGates_length, dtermGates_length,
    orChain_length, termVars_length]
  omega

theorem dispatchGates_cat (B m off : Nat) (f : Nat → Nat) :
    dispatchGates B m off f
      = (selGates B m off ++ dtermGates B m f)
        ++ orChain (B + (3 * m - 1)) (B + (2 * m - 1)) (termVars B m) := by
  rw [dispatchGates, List.append_assoc]

/-- **`dispatchGates` es bien formado**. -/
theorem dispatchGates_wf (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (m off B : Nat) (f : Nat → Nat) (hB : B = x.length + gs.length) (hoff : off < B)
    (hf : ∀ j, j < m → f j < B) (hm : 1 ≤ m) :
    GateWFList x (gs ++ dispatchGates B m off f) := by
  have h1 : GateWFList x (gs ++ selGates B m off) := selGates_wf x gs hgs m off B hB hoff
  have h2 : GateWFList x (gs ++ selGates B m off ++ dtermGates B m f) := by
    refine dtermGates_wf x gs m off B f hB h1 ?_
    intro k hk
    have := hf k hk
    omega
  have hlen : x.length + (gs ++ selGates B m off ++ dtermGates B m f).length
      = B + (3 * m - 1) := by
    rw [List.length_append, List.length_append, selGates_length, dtermGates_length, hB]
    omega
  have h3 : GateWFList x ((gs ++ selGates B m off ++ dtermGates B m f)
      ++ orChain (B + (3 * m - 1)) (B + (2 * m - 1)) (termVars B m)) := by
    refine orChain_wf (termVars B m) x
      (gs ++ selGates B m off ++ dtermGates B m f) h2
      (B + (2 * m - 1)) (B + (3 * m - 1)) hlen.symm (by omega) ?_
    intro b hb
    unfold termVars at hb
    rw [List.mem_map] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [List.mem_range] at hj
    omega
  have hcat : gs ++ dispatchGates B m off f
      = (gs ++ selGates B m off ++ dtermGates B m f)
        ++ orChain (B + (3 * m - 1)) (B + (2 * m - 1)) (termVars B m) := by
    rw [dispatchGates_cat]
    simp only [List.append_assoc]
  rw [hcat]
  exact h3

/-! ## 3. El teorema del despacho -/

/-- **El despacho elige la rama `pc`**: la salida (variable `B + 4m - 2`) vale
`(vars x gs)_{f (decUnaryAt m off x)}`. -/
theorem dispatchGates_val (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (m off B : Nat) (f : Nat → Nat) (hB : B = x.length + gs.length) (hoff : off < B)
    (hrm : off + m ≤ x.length) (hf : ∀ j, j < m → f j < B)
    (hpref : prefUnit m off x) (htop : topZero m off x) (hm : 1 ≤ m) :
    GateWFList x (gs ++ dispatchGates B m off f)
    ∧ (vars x (gs ++ dispatchGates B m off f)).getD (B + (4 * m - 2)) false
        = (vars x gs).getD (f (decUnaryAt m off x)) false := by
  refine ⟨dispatchGates_wf x gs hgs m off B f hB hoff hf hm, ?_⟩
  have h1 : GateWFList x (gs ++ selGates B m off) := selGates_wf x gs hgs m off B hB hoff
  have h2 : GateWFList x (gs ++ selGates B m off ++ dtermGates B m f) := by
    refine dtermGates_wf x gs m off B f hB h1 ?_
    intro k hk
    have := hf k hk
    omega
  have hlen : x.length + (gs ++ selGates B m off ++ dtermGates B m f).length
      = B + (3 * m - 1) := by
    rw [List.length_append, List.length_append, selGates_length, dtermGates_length, hB]
    omega
  have hcat : gs ++ dispatchGates B m off f
      = (gs ++ selGates B m off ++ dtermGates B m f)
        ++ orChain (x.length + (gs ++ selGates B m off ++ dtermGates B m f).length)
            (B + (2 * m - 1)) (termVars B m) := by
    rw [dispatchGates_cat, hlen]
    simp only [List.append_assoc]
  have hne : termVars B m ≠ [] := by
    intro h
    have hl := termVars_length B m
    rw [h] at hl
    simp at hl
    omega
  have hvs : ∀ b ∈ termVars B m,
      b < x.length + (gs ++ selGates B m off ++ dtermGates B m f).length := by
    rw [hlen]
    intro b hb
    unfold termVars at hb
    rw [List.mem_map] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [List.mem_range] at hj
    omega
  have hacc : B + (2 * m - 1)
      < x.length + (gs ++ selGates B m off ++ dtermGates B m f).length := by
    rw [hlen]; omega
  have hidx : B + (4 * m - 2)
      = x.length + (gs ++ selGates B m off ++ dtermGates B m f).length
        + (termVars B m).length - 1 := by
    rw [hlen, termVars_length]; omega
  rw [hcat, hidx]
  rw [orChain_val (termVars B m) x (gs ++ selGates B m off ++ dtermGates B m f) h2
    (B + (2 * m - 1)) (x.length + (gs ++ selGates B m off ++ dtermGates B m f).length)
    rfl hacc hvs hne]
  have hOR : orVars (vars x (gs ++ selGates B m off ++ dtermGates B m f)) (termVars B m)
      = (List.range m).any (fun j => isUnary off j x && (vars x gs).getD (f j) false) := by
    rw [show termVars B m = (List.range m).map (fun j => B + (2 * m - 1) + j) from rfl,
      orVars_map]
    apply any_eq_of_iff
    rw [List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨j, hj, hval⟩
      rw [List.mem_range] at hj
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [← dtermGates_val x gs hgs m off B f hB hoff hrm hf j hj]
      exact hval
    · rintro ⟨j, hj, hval⟩
      rw [List.mem_range] at hj
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [dtermGates_val x gs hgs m off B f hB hoff hrm hf j hj]
      exact hval
  rw [hOR]
  have hT0 : (vars x (gs ++ selGates B m off ++ dtermGates B m f)).getD
        (B + (2 * m - 1)) false
      = (isUnary off 0 x && (vars x gs).getD (f 0) false) := by
    have h := dtermGates_val x gs hgs m off B f hB hoff hrm hf 0 (by omega)
    rw [Nat.add_zero] at h
    exact h
  rw [hT0]
  rw [or_any_absorb hm (fun j => isUnary off j x && (vars x gs).getD (f j) false)]
  have hk : decUnaryAt m off x < m := by
    have := decUnaryAt_le_of_top hm hpref htop
    omega
  have honehot : ∀ j, j < m → (isUnary off j x = true ↔ j = decUnaryAt m off x) := by
    intro j hj
    rw [isUnary_iff hpref hj]
    exact ⟨Eq.symm, Eq.symm⟩
  exact any_and_of_unique hk honehot

/-! ## 4. Lectura sobre la fila: el campo `pc` como selector -/

/-- **`isPc` es uno-caliente**: en una fila válida, `isPc j` vale sii `j = pc`. -/
theorem isPc_onehot {L D : Nat} {v : Word} (h : rowOK L D v = true) :
    ∀ j, j < L + 1 → (isPc L D j v = true ↔ j = (decCfg L D v).pc) := by
  intro j hj
  rw [isPc_iff_pc h hj]
  exact ⟨Eq.symm, Eq.symm⟩

/-- **Despacho sobre la fila**: con el campo `pc` (`L+1` bits) como selector, la salida
del bloque es `(vars x gs)_{f pc}`. Es la forma en que se ensamblan las ramas por
instrucción: `f j` es la variable de salida de la rama `j`. -/
theorem dispatch_row (x : Word) (gs : List Gate) (hgs : GateWFList x gs)
    (L D : Nat) (hrow : rowOK L D x = true) (f : Nat → Nat)
    (hf : ∀ j, j < L + 1 → f j < x.length + gs.length) :
    GateWFList x (gs ++ dispatchGates (x.length + gs.length) (L + 1) (oPc L D) f)
    ∧ (vars x (gs ++ dispatchGates (x.length + gs.length) (L + 1) (oPc L D) f)).getD
        (x.length + gs.length + (4 * (L + 1) - 2)) false
      = (vars x gs).getD (f (decCfg L D x).pc) false := by
  have hf' := form_of_sat (rowOK_sat hrow)
  obtain ⟨p1, p2, _⟩ := hf'
  -- `pc` está en un campo de `L+1` bits a partir de `oPc = 0`, dentro de la fila
  have hlen : x.length = cfgLen L D := rowOK_length hrow
  have hcfg : L + 1 ≤ cfgLen L D := by rw [cfgLen_eq]; omega
  have hoff : oPc L D < x.length + gs.length := by
    simp only [oPc]; omega
  have hrm : oPc L D + (L + 1) ≤ x.length := by
    simp only [oPc]; omega
  have hval := dispatchGates_val x gs hgs (L + 1) (oPc L D) (x.length + gs.length) f
    rfl hoff hrm (fun j hj => hf j hj) p1 p2 (by omega : 1 ≤ L + 1)
  have hpc : decUnaryAt (L + 1) (oPc L D) x = (decCfg L D x).pc := rfl
  rw [hpc] at hval
  exact hval

/-! ## 5. No vacuidad: instancia sobre la fila de juguete -/

/-- **Instancia del despacho**: sobre la fila de juguete (32 bits, `pc = 1`), el bloque
de despacho con `f j = 3 + j` devuelve la salida `f 1 = 4`. Esto exhibe que las
hipótesis de `dispatchGates_val` son satisfacibles (no es un teorema vacío). -/
example : (vars (encCfg 2 1 exCfg) (dispatchGates 32 3 (oPc 2 1) (fun j => 3 + j))).getD
      (32 + (4 * 3 - 2)) false = (encCfg 2 1 exCfg).getD 4 false := by
  have hrow : rowOK 2 1 (encCfg 2 1 exCfg) = true := rowOK_enc exCfg_wf
  have hf := form_of_sat (rowOK_sat hrow)
  have hlen : (encCfg 2 1 exCfg).length = 32 := by rw [encCfg_length]; decide
  have h := dispatchGates_val (encCfg 2 1 exCfg) [] (fun _ hk => absurd hk (Nat.not_lt_zero _))
    3 (oPc 2 1) 32 (fun j => 3 + j) (by simp [hlen])
    (by decide) (by decide) (by intro j hj; omega) hf.1 hf.2.1 (by omega)
  have h2 : (vars (encCfg 2 1 exCfg) (dispatchGates 32 3 (oPc 2 1) (fun j => 3 + j))).getD
      (32 + (4 * 3 - 2)) false
      = (vars (encCfg 2 1 exCfg) []).getD ((fun j => 3 + j)
          (decUnaryAt 3 (oPc 2 1) (encCfg 2 1 exCfg))) false := by
    simpa using h.2
  rw [h2]
  rw [show decUnaryAt 3 (oPc 2 1) (encCfg 2 1 exCfg) = 1 from by decide]
  rfl

end Riveros.Cx
