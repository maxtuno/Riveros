import Riveros.StepCnf

/-!
# P14.4 (etapa 4b-5, parte 3) — El circuito de paso ensamblado

Las 38 ramas están probadas una a una: cada bloque de puertas calcula `encCfg (stepI instr)`
en la variable `x.length + gs.length + o + i`. Para obtener **un** circuito de paso hay que

1. **encadenar** los bloques de rama (uno por posición del contador) — `chain_blocks`;
2. **despachar** por el campo `pc` una capa por bit — `dispLayers`;
3. **recoger** las `cfgLen` salidas en un campo contiguo — `gatherBlock`.

## Lo que se cierra

- `take_succ_getElem`, `flatten_take_succ`, `flatten_take_mono`, `length_le_flatten_take`:
  aritmética de prefijos de una lista de bloques;
- **`chain_blocks`**: si cada bloque `j` calcula la palabra `w j` en su ventana (a partir de
  `o j` dentro del bloque), la concatenación las calcula **todas** a la vez y conserva
  `GateWFList`;
- **`dispLayers` / `dispLayers_spec`**: la cadena de `n` capas de despacho, con longitud
  `n * (4 * (L+1) - 1)` y valor: la capa `k` da el bit `bit0 + k` de `w`;
- **`gatherBlock` / `gatherBlock_spec`**: `cfgLen` puertas de copia que juntan las salidas en
  un campo contiguo;
- **`step_gates_of_branches`**: el ensamblaje completo (despachos + recogida), con el bit `i`
  de la fila siguiente en `x.length + gs.length + cfgLen * (4*(L+1)-1) + i`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib). Fuente: P14.4 etapa 4b-5
(plan `docs/PLAN_PRUEBAS_LEAN.md`).
-/

namespace Riveros.Cx

/-! ## 1. Prefijos de una lista de bloques -/

/-- `take (n+1)` de una lista es `take n` más el elemento `n`. -/
theorem take_succ_getElem : (bl : List (List Gate)) → (n : Nat) → (hn : n < bl.length) →
    bl.take (n + 1) = bl.take n ++ [bl[n]]
  | [], n, hn => absurd hn (Nat.not_lt_zero n)
  | _ :: _, 0, _ => rfl
  | b :: bs, n + 1, hn => by
      rw [List.take_succ_cons, List.take_succ_cons]
      have hn' : n < bs.length := by simp at hn; omega
      rw [take_succ_getElem bs n hn']
      simp

/-- El `flatten` del prefijo `n+1` es el del prefijo `n` más el bloque `n`. -/
theorem flatten_take_succ (bl : List (List Gate)) (n : Nat) (hn : n < bl.length) :
    (bl.take (n + 1)).flatten = (bl.take n).flatten ++ bl[n] := by
  rw [take_succ_getElem bl n hn, List.flatten_append]
  simp only [List.flatten_singleton]

/-- Un prefijo no pasa del total. -/
theorem flatten_take_le_self (bl : List (List Gate)) (m : Nat) :
    (bl.take m).flatten.length ≤ bl.flatten.length := by
  have h1 : (bl.take m).flatten ++ (bl.drop m).flatten = bl.flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  rw [← h1, List.length_append]
  exact Nat.le_add_right _ _

/-- La longitud del `flatten` de un prefijo crece con el prefijo. -/
theorem flatten_take_mono (bl : List (List Gate)) {m n : Nat} (hmn : m ≤ n) :
    (bl.take m).flatten.length ≤ (bl.take n).flatten.length := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show m + (d + 1) = (m + d) + 1 from by omega]
      by_cases hlt : m + d < bl.length
      · rw [flatten_take_succ bl (m + d) hlt, List.length_append]
        omega
      · have h1 : bl.take (m + d + 1) = bl.take (m + d) := by
          rw [List.take_add_one, List.getElem?_eq_none (by omega)]
          simp
        rw [h1]
        exact ih (Nat.le_add_right m d)

/-- Si el bloque `j` está en el prefijo `n`, su longitud no pasa del `flatten` de `n`. -/
theorem length_le_flatten_take (bl : List (List Gate)) {n j : Nat} (hj : j < n)
    (hn : j < bl.length) :
    (bl[j]'hn).length ≤ (bl.take n).flatten.length := by
  have hA : (bl[j]'hn).length ≤ (bl.take (j + 1)).flatten.length := by
    rw [flatten_take_succ bl j hn, List.length_append]
    omega
  have hB : (bl.take (j + 1)).flatten.length ≤ (bl.take n).flatten.length :=
    flatten_take_mono bl (show j + 1 ≤ n by omega)
  omega

/-! ## 2. Encadenar bloques que calculan palabras -/

/-- **Cadena de bloques (prefijo)**: si cada bloque `j` calcula la palabra `w j` en su
ventana (a partir de `o j` dentro del bloque), el prefijo `n` los calcula todos a la vez. -/
theorem chain_blocks_prefix {L D : Nat} {x : Word}
    (bl : List (List Gate)) (w : Nat → Word) (o : Nat → Nat)
    (hlen : ∀ j (hj : j < bl.length), o j + cfgLen L D ≤ (bl[j]'hj).length)
    (hspec : ∀ j (hj : j < bl.length) (gs : List Gate), GateWFList x gs →
      GateWFList x (gs ++ bl[j]'hj)
      ∧ ∀ i, i < cfgLen L D →
          (vars x (gs ++ bl[j]'hj)).getD (x.length + gs.length + o j + i) false
            = (w j).getD i false) :
    ∀ n, n ≤ bl.length → ∀ (gs : List Gate), GateWFList x gs →
      GateWFList x (gs ++ (bl.take n).flatten)
      ∧ ∀ j (_hj : j < n) (i : Nat), i < cfgLen L D →
          (vars x (gs ++ (bl.take n).flatten)).getD
              (x.length + gs.length + (bl.take j).flatten.length + o j + i) false
            = (w j).getD i false := by
  intro n
  induction n with
  | zero =>
      intro _ gs hgs
      exact ⟨by simpa using hgs, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
      intro hn gs hgs
      have hnlt : n < bl.length := by omega
      have hbn : n ≤ bl.length := by omega
      obtain ⟨hgsA, hvalA⟩ := ih hbn gs hgs
      obtain ⟨hgsB, hvalB⟩ := hspec n hnlt (gs ++ (bl.take n).flatten) hgsA
      have hfs : (bl.take (n + 1)).flatten = (bl.take n).flatten ++ bl[n]'hnlt :=
        flatten_take_succ bl n hnlt
      have hgsEq : gs ++ (bl.take (n + 1)).flatten
          = (gs ++ (bl.take n).flatten) ++ bl[n]'hnlt := by
        rw [hfs, List.append_assoc]
      refine ⟨?_, ?_⟩
      · rw [hgsEq]; exact hgsB
      · intro j hj i hi
        rw [hgsEq]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · -- un bloque anterior: sus valores se conservan
          have hjn : j < n := hlt
          have hjnlt : j < bl.length := by omega
          have hidx : x.length + gs.length + (bl.take j).flatten.length + o j + i
              < (vars x (gs ++ (bl.take n).flatten)).length := by
            rw [vars_length, List.length_append]
            have h1 := hlen j hjnlt
            have h2 : (bl.take j).flatten.length + (bl[j]'hjnlt).length
                = (bl.take (j + 1)).flatten.length := by
              rw [flatten_take_succ bl j hjnlt, List.length_append]
            have h3 : (bl.take (j + 1)).flatten.length ≤ (bl.take n).flatten.length :=
              flatten_take_mono bl (show j + 1 ≤ n by omega)
            omega
          rw [vars_append_getD x (gs ++ (bl.take n).flatten) (bl[n]'hnlt) _ hidx]
          exact hvalA j hjn i hi
        · -- el bloque `n`
          rw [heq]
          have hbase : x.length + gs.length + (bl.take n).flatten.length
              = x.length + (gs ++ (bl.take n).flatten).length := by
            rw [List.length_append, Nat.add_assoc]
          rw [hbase]
          exact hvalB i hi

/-- **Cadena de bloques** (forma final, sobre el `flatten` completo). -/
theorem chain_blocks {L D : Nat} {x : Word}
    (bl : List (List Gate)) (w : Nat → Word) (o : Nat → Nat)
    (hlen : ∀ j (hj : j < bl.length), o j + cfgLen L D ≤ (bl[j]'hj).length)
    (hspec : ∀ j (hj : j < bl.length) (gs : List Gate), GateWFList x gs →
      GateWFList x (gs ++ bl[j]'hj)
      ∧ ∀ i, i < cfgLen L D →
          (vars x (gs ++ bl[j]'hj)).getD (x.length + gs.length + o j + i) false
            = (w j).getD i false)
    (gs : List Gate) (hgs : GateWFList x gs) :
    GateWFList x (gs ++ bl.flatten)
    ∧ ∀ j (_hj : j < bl.length) (i : Nat), i < cfgLen L D →
        (vars x (gs ++ bl.flatten)).getD
            (x.length + gs.length + (bl.take j).flatten.length + o j + i) false
          = (w j).getD i false := by
  have h := chain_blocks_prefix (L := L) (D := D) (x := x) bl w o hlen hspec
    bl.length (Nat.le_refl _) gs hgs
  rw [List.take_length] at h
  exact h

/-! ## 3. La cadena de despachos por el campo `pc` -/

/-- `flatMap` sobre `range (n+1)` es el de `range n` más el término `n`. -/
theorem flatMap_range_succ (g : Nat → List Gate) (n : Nat) :
    (List.range (n + 1)).flatMap g = (List.range n).flatMap g ++ g n := by
  rw [List.range_succ, List.flatMap_append]
  simp

/-- La capa `k` de despacho: `cfgLen` bits despachados con `f t + bit0`. -/
def dispLayer (L D : Nat) (f : Nat → Nat) (bit0 B : Nat) : List Gate :=
  dispatchGates B (L + 1) (oPc L D) (fun t => f t + bit0)

/-- Cadena de `n` capas de despacho a partir del bit `bit0` y de la base `B0`. -/
def dispLayers (L D : Nat) (f : Nat → Nat) (n bit0 B0 : Nat) : List Gate :=
  (List.range n).flatMap
    (fun k => dispLayer L D f (bit0 + k) (B0 + k * (4 * (L + 1) - 1)))

theorem dispLayers_succ (L D : Nat) (f : Nat → Nat) (n bit0 B0 : Nat) :
    dispLayers L D f (n + 1) bit0 B0
      = dispLayers L D f n bit0 B0
        ++ dispLayer L D f (bit0 + n) (B0 + n * (4 * (L + 1) - 1)) := by
  unfold dispLayers
  exact flatMap_range_succ (fun k => dispLayer L D f (bit0 + k) (B0 + k * (4 * (L + 1) - 1))) n

theorem dispLayers_length (L D : Nat) (f : Nat → Nat) :
    (n bit0 B0 : Nat) → (dispLayers L D f n bit0 B0).length = n * (4 * (L + 1) - 1)
  | 0, _, _ => by simp [dispLayers]
  | n + 1, bit0, B0 => by
      rw [dispLayers_succ, List.length_append, dispLayers_length L D f n bit0 B0]
      unfold dispLayer
      rw [dispatchGates_length _ (L + 1) _ _ (by omega)]
      exact (Nat.succ_mul n (4 * (L + 1) - 1)).symm

/-- Variable de la salida de la capa `k`, con base `B0`. -/
def dispOut (L k B0 : Nat) : Nat := B0 + k * (4 * (L + 1) - 1) + (4 * (L + 1) - 2)

/-- **Valor de la cadena de despachos**: la capa `k` da el bit `bit0 + k` de `w`. -/
theorem dispLayers_spec {L D : Nat} {x : Word} (hrow : rowOK L D x = true)
    (gs0 : List Gate) (hgs0 : GateWFList x gs0)
    (f : Nat → Nat) (w : Word)
    (hf : ∀ t, t < L + 1 → ∀ bit, bit < cfgLen L D → f t + bit < x.length + gs0.length)
    (hval : ∀ bit, bit < cfgLen L D →
      (vars x gs0).getD (f (decCfg L D x).pc + bit) false = w.getD bit false) :
    ∀ n (bit0 : Nat), bit0 + n ≤ cfgLen L D →
      GateWFList x (gs0 ++ dispLayers L D f n bit0 (x.length + gs0.length))
      ∧ ∀ k, k < n →
          (vars x (gs0 ++ dispLayers L D f n bit0 (x.length + gs0.length))).getD
              (dispOut L k (x.length + gs0.length)) false
            = w.getD (bit0 + k) false := by
  intro n
  induction n with
  | zero =>
      intro bit0 _
      exact ⟨by show GateWFList x (gs0 ++ []); simpa using hgs0,
        fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
      intro bit0 hle
      obtain ⟨hgsA, hvalA⟩ := ih bit0 (by omega : bit0 + n ≤ cfgLen L D)
      obtain ⟨G, hG⟩ : ∃ G : List Gate,
          G = gs0 ++ dispLayers L D f n bit0 (x.length + gs0.length) := ⟨_, rfl⟩
      have hGA : GateWFList x G := by rw [hG]; exact hgsA
      have hGl : G.length = gs0.length + n * (4 * (L + 1) - 1) := by
        rw [hG, List.length_append, dispLayers_length]
      have hbase : x.length + G.length = (x.length + gs0.length) + n * (4 * (L + 1) - 1) := by
        rw [hGl]; omega
      have hfN : ∀ t, t < L + 1 → (f t + (bit0 + n)) < x.length + G.length := by
        intro t ht
        have h1 := hf t ht (bit0 + n) (by omega)
        omega
      obtain ⟨hgsB, hvalB⟩ := dispatch_row x G hGA L D hrow
        (fun t => f t + (bit0 + n)) hfN
      have hsucc := dispLayers_succ L D f n bit0 (x.length + gs0.length)
      have hgsEq : gs0 ++ dispLayers L D f (n + 1) bit0 (x.length + gs0.length)
          = G ++ dispLayer L D f (bit0 + n)
              ((x.length + gs0.length) + n * (4 * (L + 1) - 1)) := by
        rw [hsucc, ← List.append_assoc, ← hG]
      refine ⟨?_, ?_⟩
      · rw [hgsEq]
        unfold dispLayer
        rw [← hbase]
        exact hgsB
      · intro k hk
        rw [hgsEq]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
        · -- una capa anterior: su valor se conserva
          have hidx : dispOut L k (x.length + gs0.length) < (vars x G).length := by
            rw [vars_length, hGl]
            unfold dispOut
            have hs : k + 1 ≤ n := by omega
            have hm : (k + 1) * (4 * (L + 1) - 1) ≤ n * (4 * (L + 1) - 1) :=
              Nat.mul_le_mul_right _ hs
            rw [Nat.add_mul, Nat.one_mul] at hm
            omega
          rw [vars_append_getD x G _ _ hidx, hG]
          exact hvalA k hlt
        · -- la capa `n`
          rw [heq]
          have hto : dispOut L n (x.length + gs0.length)
              = x.length + G.length + (4 * (L + 1) - 2) := by
            rw [hbase]; unfold dispOut; omega
          rw [hto]
          unfold dispLayer
          rw [← hbase]
          rw [hvalB]
          have hread : (vars x G).getD (f (decCfg L D x).pc + (bit0 + n)) false
              = (vars x gs0).getD (f (decCfg L D x).pc + (bit0 + n)) false := by
            have hpclt : (decCfg L D x).pc < L + 1 := by
              have h := (wf_decCfg hrow).1
              omega
            have hidx2 : f (decCfg L D x).pc + (bit0 + n) < (vars x gs0).length := by
              rw [vars_length]
              have h1 := hf _ hpclt (bit0 + n) (by omega)
              omega
            rw [hG]
            exact vars_append_getD x gs0 _ _ hidx2
          rw [hread, hval (bit0 + n) (by omega)]

/-! ## 4. La recogida: `cfgLen` copias en un campo contiguo -/

/-- Bloque de recogida: copia la salida de cada capa en un campo contiguo. -/
def gatherBlock (L D B0 : Nat) : List Gate :=
  asgGateList (cfgLen L D) (fun i => Gate.conj (dispOut L i B0) (dispOut L i B0))

theorem gatherBlock_length (L D B0 : Nat) : (gatherBlock L D B0).length = cfgLen L D :=
  asgGateList_length _ _

/-- **Valor de la recogida**: las `cfgLen` copias dan `w` bit a bit. -/
theorem gatherBlock_spec {L D : Nat} {x : Word} (gs : List Gate) (hgs : GateWFList x gs)
    (B0 : Nat) (w : Word)
    (hfit : ∀ i, i < cfgLen L D → dispOut L i B0 < x.length + gs.length)
    (hval : ∀ i, i < cfgLen L D →
      (vars x gs).getD (dispOut L i B0) false = w.getD i false) :
    GateWFList x (gs ++ gatherBlock L D B0)
    ∧ ∀ i, i < cfgLen L D →
        (vars x (gs ++ gatherBlock L D B0)).getD (x.length + gs.length + i) false
          = w.getD i false := by
  have hsp : GateSpec x gs := ⟨gateOK_of_wfList x gs hgs, hgs⟩
  obtain ⟨hsp2, hval2⟩ := asgGateList_spec x gs hsp (cfgLen L D)
    (fun i => Gate.conj (dispOut L i B0) (dispOut L i B0))
    (by
      intro i hi k hk
      simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with hk | hk <;> rw [hk]
      · exact hfit i hi
      · exact hfit i hi)
  have hgb : gatherBlock L D B0
      = asgGateList (cfgLen L D) (fun i => Gate.conj (dispOut L i B0) (dispOut L i B0)) := rfl
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hgb]; exact hsp2.2
  · rw [hgb]
    rw [hval2 i hi]
    show ((vars x gs).getD (dispOut L i B0) false && (vars x gs).getD (dispOut L i B0) false)
      = w.getD i false
    rw [Bool.and_self, hval i hi]

/-! ## 5. El ensamblaje: despachos + recogida -/

/-- **El ensamblaje del paso**: si el área de ramas calcula la palabra `w` (la fila siguiente)
en la variable `f (pc) + i` para el contador `pc` actual, entonces las `cfgLen` capas de
despacho más la recogida producen `w` entera en un campo contiguo. -/
theorem step_gates_of_branches {L D : Nat} {x : Word} (hrow : rowOK L D x = true)
    (gs0 : List Gate) (hgs0 : GateWFList x gs0)
    (f : Nat → Nat) (w : Word)
    (hf : ∀ t, t < L + 1 → ∀ bit, bit < cfgLen L D → f t + bit < x.length + gs0.length)
    (hval : ∀ bit, bit < cfgLen L D →
      (vars x gs0).getD (f (decCfg L D x).pc + bit) false = w.getD bit false) :
    GateWFList x (gs0 ++ dispLayers L D f (cfgLen L D) 0 (x.length + gs0.length)
        ++ gatherBlock L D (x.length + gs0.length))
    ∧ ∀ i, i < cfgLen L D →
        (vars x (gs0 ++ dispLayers L D f (cfgLen L D) 0 (x.length + gs0.length)
            ++ gatherBlock L D (x.length + gs0.length))).getD
            (x.length + gs0.length
              + cfgLen L D * (4 * (L + 1) - 1) + i) false
          = w.getD i false := by
  obtain ⟨hgsL, hvalL⟩ := dispLayers_spec (L := L) (D := D) hrow gs0 hgs0 f w hf hval
    (cfgLen L D) 0 (by omega : 0 + cfgLen L D ≤ cfgLen L D)
  have hLlen : (dispLayers L D f (cfgLen L D) 0 (x.length + gs0.length)).length
      = cfgLen L D * (4 * (L + 1) - 1) := dispLayers_length L D f _ _ _
  have hfit : ∀ i, i < cfgLen L D →
      dispOut L i (x.length + gs0.length)
        < x.length + (gs0 ++ dispLayers L D f (cfgLen L D) 0 (x.length + gs0.length)).length := by
    intro i hi
    rw [List.length_append, hLlen]
    unfold dispOut
    have hs : i + 1 ≤ cfgLen L D := by omega
    have hm : (i + 1) * (4 * (L + 1) - 1) ≤ cfgLen L D * (4 * (L + 1) - 1) :=
      Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  have hvalG : ∀ i, i < cfgLen L D →
      (vars x (gs0 ++ dispLayers L D f (cfgLen L D) 0 (x.length + gs0.length))).getD
          (dispOut L i (x.length + gs0.length)) false
        = w.getD i false := fun i hi => by simpa using hvalL i hi
  obtain ⟨hgsG, hvalG2⟩ := gatherBlock_spec
    (gs := gs0 ++ dispLayers L D f (cfgLen L D) 0 (x.length + gs0.length))
    hgsL (x.length + gs0.length) w hfit hvalG
  have hEq : gs0 ++ (dispLayers L D f (cfgLen L D) 0 (x.length + gs0.length)
        ++ gatherBlock L D (x.length + gs0.length))
      = (gs0 ++ dispLayers L D f (cfgLen L D) 0 (x.length + gs0.length))
        ++ gatherBlock L D (x.length + gs0.length) := by
    rw [List.append_assoc]
  refine ⟨?_, fun i hi => ?_⟩
  · exact hgsG
  · refine id ?_
    have hpos : x.length + gs0.length + cfgLen L D * (4 * (L + 1) - 1) + i
        = x.length + (gs0 ++ dispLayers L D f (cfgLen L D) 0 (x.length + gs0.length)).length + i := by
      rw [List.length_append, hLlen]; omega
    rw [hpos]
    exact hvalG2 i hi

/-! ## 6. No vacuidad: instancias sobre la fila de juguete -/

/-- La cadena de una capa de despacho tiene longitud `4*(L+1) - 1`. -/
example : (dispLayers 2 1 (fun t => t) 1 0 0).length = 4 * 3 - 1 := by
  rw [dispLayers_length]

/-- La cadena de `cfgLen = 32` capas tiene longitud `32 * (4*3 - 1)`. -/
example : (dispLayers 2 1 (fun t => t) (cfgLen 2 1) 0 0).length
    = cfgLen 2 1 * (4 * (2 + 1) - 1) := dispLayers_length 2 1 (fun t => t) _ _ _

/-- El bloque de recogida tiene `cfgLen` puertas. -/
example : (gatherBlock 2 1 0).length = 32 := by
  rw [gatherBlock_length]; decide

end Riveros.Cx
