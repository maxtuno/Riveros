import Riveros.CompileMachine

/-!
# P14.4 (etapa 3) — Configuración codificada como vector de bits

La etapa 1 (`Machine.lean`) acotó el estado por `L0`; la etapa 2 (`CompileMachine.lean`)
dejó el control como **datos** (`pc : Nat` y pila de contadores `cs : List Nat`). Aquí se
empaqueta una configuración

```
c = (pc, cs, s)   con   s = (input, read, wit, wread, aux, out, flag, acc)
```

como un `Word` (vector de bits) de **longitud fija** `cfgLen L D`, con `L` la cota de
tamaño (`L0 s ≤ L`) y `D` la cota de profundidad de la pila (`|cs| ≤ D`).

## Disposición de los campos

| campo | offset | longitud | codificación |
|---|---|---|---|
| `pc` | `oPc` | `L+1` | unario |
| `\|cs\|` | `oCsN` | `D+1` | unario |
| `cs` | `oCs` | `D·(L+1)` | `D` celdas unarias, relleno `0` |
| `read` | `oRd` | `L+1` | unario |
| `wread` | `oWrd` | `L+1` | unario |
| `out, flag, acc` | `oFl` | `3` | bits |
| `input` | `oInp` | `(L+1)+L` | longitud unaria + `L` bits de contenido |
| `wit` | `oWit` | `(L+1)+L` | idem |
| `aux` | `oAux` | `(L+1)+L` | idem |

La codificación de un número `k` en **unario** (`unary m k`: el bit `i` vale `i < k`) es
lo que hace que la transición de la máquina plana sea una función booleana local: con el
unario, `k+1` o `k-1` son desplazamientos de bits, `c ≤ 1` es un bit, `enterB` copia un
campo a otro y `read < i` es un bit. Eso es lo que la etapa 4 necesita para escribir las
cláusulas de transición (cada bit de la fila `t+1` depende de a lo sumo 2 bits de la
fila `t`, más constantes del programa).

## Por qué hace falta la longitud delante de cada cinta

`aux` es una pila de longitud variable (`L0` la acota, pero no la fija). Rellenar a
ceros sin más colapsaría `[]` y `[false]`; por eso cada cinta lleva su longitud en unario
delante: `dataField L w = unary (L+1) |w| ++ pad L w`. Con la longitud delante, el par
(longitud, contenido rellenado) codifica `w` sin pérdida (`decData`, aquí `decInp_enc`,
`decWit_enc`, `decAux_enc`).

## Resultados

- `unary`, `pad`, `readBits` y sus lemas;
- `oPc … cfgLen`, `encBit`, `encCfg`, `encCfg_length`;
- `WF` (buena formación: cotas de `pc`, pila, cursores y cintas) y las lecturas por campo
  `encCfg_pc`, `encCfg_csN`, `encCfg_stack`, `encCfg_rd`, `encCfg_wrd`, `encCfg_out/flag/acc`,
  `encCfg_inp_len/bit`, `encCfg_wit_len/bit`, `encCfg_aux_len/bit`;
- `decUnaryAt`, `decCfg`, y **`decCfg_enc`**: `WF c → decCfg (encCfg c) = c`;
- **`encCfg_inj`**: la codificación es inyectiva en configuraciones bien formadas;
- `packCfg`, `stepCfg` (`istep` con absorción en `pc = endPc`), `citer`, y
  **`reachI_stepCfg`**: la alcanzabilidad `ReachI` es exactamente la iteración de
  `stepCfg`.

Estatuto: [DEMOSTRADO] en Lean 4 (núcleo, sin Mathlib).
-/

namespace Riveros.Cx

/-! ## Bits: unarios, relleno y lectura -/

/-- `unary m k`: `m` bits; el bit `i` vale `true` sii `i < k`. -/
def unary (m k : Nat) : Word := (List.range m).map (fun i => decide (i < k))

theorem unary_length (m k : Nat) : (unary m k).length = m := by
  simp [unary]

theorem unary_getD {m k i : Nat} (hi : i < m) :
    (unary m k).getD i false = decide (i < k) := by
  rw [unary, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- `getD` de una concatenación. -/
theorem getD_append (a b : Word) (i : Nat) :
    (a ++ b).getD i false
      = if i < a.length then a.getD i false else b.getD (i - a.length) false := by
  by_cases h : i < a.length
  · rw [ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    rw [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    rw [List.getD_eq_getElem?_getD]

theorem getD_append_left (a b : Word) {i : Nat} (h : i < a.length) :
    (a ++ b).getD i false = a.getD i false := by
  rw [getD_append, ite_eq_left h]

theorem getD_append_right (a b : Word) {i : Nat} (h : a.length ≤ i) :
    (a ++ b).getD i false = b.getD (i - a.length) false := by
  rw [getD_append, ite_eq_right (by omega)]

theorem getD_of_length_le {w : Word} {i : Nat} (h : w.length ≤ i) :
    w.getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- Relleno de `w` a longitud `m` con `false`. -/
def pad (m : Nat) (w : Word) : Word := w ++ List.replicate (m - w.length) false

theorem pad_getD (m : Nat) (w : Word) (i : Nat) :
    (pad m w).getD i false = w.getD i false := by
  unfold pad
  by_cases h : i < w.length
  · rw [getD_append_left _ _ h]
  · rw [getD_append_right _ _ (by omega), getD_of_length_le (w := w) (by omega)]
    by_cases h2 : i - w.length < m - w.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left h2]
      simp
    · rw [getD_of_length_le (w := List.replicate (m - w.length) false)]
      rw [List.length_replicate]
      omega

theorem pad_length {m : Nat} {w : Word} (h : w.length ≤ m) : (pad m w).length = m := by
  unfold pad
  rw [List.length_append, List.length_replicate]
  omega

/-- Conteo de bits `true` en un unario: `countP` de un prefijo de `range`. -/
theorem countP_range_lt (m k : Nat) :
    (List.range m).countP (fun i => decide (i < k)) = Nat.min m k := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.countP_append, ih]
      by_cases h : n < k
      · have h1 : decide (n < k) = true := decide_eq_true h
        have hm1 : Nat.min n k = n := Nat.min_eq_left (by omega)
        have hm2 : Nat.min (n + 1) k = n + 1 := Nat.min_eq_left (by omega)
        simp [List.countP_nil, h1, hm1, hm2]
      · have h1 : decide (n < k) = false := decide_eq_false h
        have hm1 : Nat.min n k = k := Nat.min_eq_right (by omega)
        have hm2 : Nat.min (n + 1) k = k := Nat.min_eq_right (by omega)
        simp [List.countP_nil, h1, hm1, hm2]

theorem countP_congr_range (m : Nat) (f g : Nat → Bool)
    (h : ∀ i, i < m → f i = g i) :
    (List.range m).countP f = (List.range m).countP g := by
  induction m with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.countP_append, List.countP_append,
        ih (fun i hi => h i (by omega))]
      have hn := h n (Nat.lt_succ_self n)
      show (List.range n).countP g + List.countP f [n]
        = (List.range n).countP g + List.countP g [n]
      rw [List.countP_cons, List.countP_cons, List.countP_nil, List.countP_nil, hn]

/-- `readBits k off v`: los `k` bits de `v` que empiezan en `off`. -/
def readBits : Nat → Nat → Word → Word
  | 0, _, _ => []
  | k + 1, off, v => v.getD off false :: readBits k (off + 1) v

theorem readBits_congr {v w : Word} {k : Nat} : ∀ (o1 o2 : Nat),
    (∀ i, i < k → v.getD (o1 + i) false = w.getD (o2 + i) false) →
    readBits k o1 v = readBits k o2 w := by
  intro o1 o2
  induction k generalizing o1 o2 with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      show v.getD o1 false :: readBits n (o1 + 1) v
        = w.getD o2 false :: readBits n (o2 + 1) w
      have h0 := h 0 (by omega)
      rw [Nat.add_zero, Nat.add_zero] at h0
      rw [h0]
      congr 1
      refine ih (o1 + 1) (o2 + 1) (fun i hi => ?_)
      have h' := h (i + 1) (by omega)
      have e1 : o1 + (i + 1) = o1 + 1 + i := by omega
      have e2 : o2 + (i + 1) = o2 + 1 + i := by omega
      rw [e1, e2] at h'
      exact h'

theorem readBits_cons (k off : Nat) (x : Bool) (xs : Word) :
    readBits k (off + 1) (x :: xs) = readBits k off xs := by
  induction k generalizing off with
  | zero => rfl
  | succ n ih =>
      show (x :: xs).getD (off + 1) false :: readBits n (off + 2) (x :: xs)
        = xs.getD off false :: readBits n (off + 1) xs
      rw [List.getD_cons_succ]
      congr 1
      have h := ih (off + 1)
      have e : off + 2 = off + 1 + 1 := by omega
      rw [e, h]

theorem readBits_self : (w : Word) → readBits w.length 0 w = w
  | [] => rfl
  | x :: xs => by
      show (x :: xs).getD 0 false :: readBits xs.length (0 + 1) (x :: xs) = x :: xs
      rw [readBits_cons xs.length 0 x xs, readBits_self xs]
      rfl

/-! ## Configuraciones y buena formación -/

/-- Configuración de la máquina plana: contador de programa, pila de contadores, estado. -/
structure Cfg where
  pc : Nat
  cs : List Nat
  st : St
  deriving DecidableEq, Repr

/-- Configuración inicial sobre el estado `s`: `pc = 0`, pila vacía. -/
def initCfg (s : St) : Cfg := ⟨0, [], s⟩

/-- Buena formación para los parámetros `(L, D)`: todo valor numérico cabe en un contador
de `L+1` bits, la pila cabe en `D` celdas y las tres cintas en `L` bits. -/
def WF (L D : Nat) (c : Cfg) : Prop :=
  c.pc ≤ L ∧ c.cs.length ≤ D ∧ (∀ k ∈ c.cs, k ≤ L) ∧ c.st.read ≤ L ∧ c.st.wread ≤ L
    ∧ c.st.input.length ≤ L ∧ c.st.wit.length ≤ L ∧ c.st.aux.length ≤ L

/-! ## Disposición de los campos -/

def oPc (_L : Nat) (_D : Nat) : Nat := 0

def oCsN (L _D : Nat) : Nat := L + 1

def oCs (L D : Nat) : Nat := (L + 1) + (D + 1)

def oRd (L D : Nat) : Nat := oCs L D + D * (L + 1)

def oWrd (L D : Nat) : Nat := oRd L D + (L + 1)

def oFl (L D : Nat) : Nat := oWrd L D + (L + 1)

def oInp (L D : Nat) : Nat := oFl L D + 3

def oWit (L D : Nat) : Nat := oInp L D + ((L + 1) + L)

def oAux (L D : Nat) : Nat := oWit L D + ((L + 1) + L)

def cfgLen (L D : Nat) : Nat := oAux L D + ((L + 1) + L)

/-! Ecuaciones de cada offset con su predecesor (`rfl`: son definiciones). -/
theorem oCs_eq (L D : Nat) : oCs L D = oCsN L D + (D + 1) := rfl
theorem oRd_eq (L D : Nat) : oRd L D = oCs L D + D * (L + 1) := rfl
theorem oWrd_eq (L D : Nat) : oWrd L D = oRd L D + (L + 1) := rfl
theorem oFl_eq (L D : Nat) : oFl L D = oWrd L D + (L + 1) := rfl
theorem oInp_eq (L D : Nat) : oInp L D = oFl L D + 3 := rfl
theorem oWit_eq (L D : Nat) : oWit L D = oInp L D + ((L + 1) + L) := rfl
theorem oAux_eq (L D : Nat) : oAux L D = oWit L D + ((L + 1) + L) := rfl
theorem cfgLen_eq (L D : Nat) : cfgLen L D = oAux L D + ((L + 1) + L) := rfl

/-- Orden de los offsets (todos por debajo de `cfgLen`). -/
theorem offsets_lt (L D : Nat) :
    oPc L D < oCsN L D ∧ oCsN L D < oCs L D ∧ oCs L D ≤ oRd L D ∧ oRd L D < oWrd L D
      ∧ oWrd L D < oFl L D ∧ oFl L D < oInp L D ∧ oInp L D < oWit L D
      ∧ oWit L D < oAux L D ∧ oAux L D < cfgLen L D := by
  simp only [cfgLen, oAux, oWit, oInp, oFl, oWrd, oRd, oCs, oCsN, oPc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem le_cfgLen_oCs (L D : Nat) : oCs L D ≤ cfgLen L D := by
  have h := offsets_lt L D
  omega

theorem le_cfgLen_oRd (L D : Nat) : oRd L D ≤ cfgLen L D := by
  have h := offsets_lt L D
  omega

theorem le_cfgLen_oWrd (L D : Nat) : oWrd L D ≤ cfgLen L D := by
  have h := offsets_lt L D
  omega

theorem le_cfgLen_oInp (L D : Nat) : oInp L D ≤ cfgLen L D := by
  have h := offsets_lt L D
  omega

theorem le_cfgLen_oWit (L D : Nat) : oWit L D ≤ cfgLen L D := by
  have h := offsets_lt L D
  omega

theorem le_cfgLen_oCsN (L D : Nat) : oCsN L D ≤ cfgLen L D := by
  have h := offsets_lt L D
  omega

/-! ## Campos: pila y cintas -/

/-- La pila como `D` celdas unarias; las celdas que sobran valen `0` (todo ceros). -/
def stackField (D L : Nat) : List Nat → Word
  | [] => List.replicate (D * (L + 1)) false
  | k :: rest => unary (L + 1) k ++ stackField (D - 1) L rest

/-- `D` celdas unarias de ancho `L+1`: la celda `j` lleva `cs.getD j 0`. -/
theorem stackField_length {L : Nat} : (cs : List Nat) → (D : Nat) → cs.length ≤ D →
    (stackField D L cs).length = D * (L + 1)
  | [], D, _ => by
      simp [stackField]
  | k :: rest, D, h => by
      have hD1 : 1 ≤ D := by simp at h; omega
      have hrest : rest.length ≤ D - 1 := by simp at h; omega
      show (unary (L + 1) k ++ stackField (D - 1) L rest).length = D * (L + 1)
      rw [List.length_append, unary_length, stackField_length rest (D - 1) hrest]
      have e : D = (D - 1) + 1 := by omega
      have hm : (D - 1) * (L + 1) + (L + 1) = D * (L + 1) := by
        calc (D - 1) * (L + 1) + (L + 1) = ((D - 1) + 1) * (L + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
          _ = D * (L + 1) := by rw [← e]
      omega

theorem stackField_getD {L : Nat} : (cs : List Nat) → (D j i : Nat) → cs.length ≤ D →
    j < D → i < L + 1 →
    (stackField D L cs).getD (j * (L + 1) + i) false = decide (i < cs.getD j 0)
  | [], D, j, i, _, hj, hi => by
      have hlt : j * (L + 1) + i < D * (L + 1) := by
        have h1 : j * (L + 1) + i < j * (L + 1) + (L + 1) := by omega
        have h2 : j * (L + 1) + (L + 1) = (j + 1) * (L + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have h3 : (j + 1) * (L + 1) ≤ D * (L + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hdec : decide (i < ([] : List Nat).getD j 0) = false := by
        show decide (i < 0) = false
        exact decide_eq_false (by omega)
      rw [hdec]
      show (List.replicate (D * (L + 1)) false).getD (j * (L + 1) + i) false = false
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hlt]
      rfl
  | k :: rest, D, j, i, h, hj, hi => by
      have hrest : rest.length ≤ D - 1 := by simp at h; omega
      cases j with
      | zero =>
          show (unary (L + 1) k ++ stackField (D - 1) L rest).getD (0 * (L + 1) + i) false
            = decide (i < (k :: rest).getD 0 0)
          rw [Nat.zero_mul, Nat.zero_add,
            getD_append_left _ _ (by rw [unary_length]; omega), unary_getD hi]
          rfl
      | succ j' =>
          show (unary (L + 1) k ++ stackField (D - 1) L rest).getD
              ((j' + 1) * (L + 1) + i) false = decide (i < (k :: rest).getD (j' + 1) 0)
          have hidx : (j' + 1) * (L + 1) + i = (L + 1) + (j' * (L + 1) + i) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hidx, getD_append_right _ _ (by rw [unary_length]; omega), unary_length]
          have e : (L + 1) + (j' * (L + 1) + i) - (L + 1) = j' * (L + 1) + i := by omega
          rw [e, stackField_getD rest (D - 1) j' i hrest (by omega) hi, List.getD_cons_succ]

/-- Campo de datos: longitud en unario (`L+1` bits) y contenido rellenado a `L` bits. -/
def dataField (L : Nat) (w : Word) : Word := unary (L + 1) w.length ++ pad L w

theorem dataField_getD_len {L : Nat} {w : Word} {i : Nat} (hi : i < L + 1) :
    (dataField L w).getD i false = decide (i < w.length) := by
  unfold dataField
  rw [getD_append_left _ _ (by rw [unary_length]; omega), unary_getD hi]

theorem dataField_getD_bit {L : Nat} {w : Word} (i : Nat) :
    (dataField L w).getD (L + 1 + i) false = w.getD i false := by
  unfold dataField
  rw [getD_append_right _ _ (by rw [unary_length]; omega), unary_length]
  have e : L + 1 + i - (L + 1) = i := by omega
  rw [e, pad_getD]

/-! ## La codificación -/

/-- Bit `i` de la codificación (fuera de rango: `false`). -/
def encBit (L D : Nat) (c : Cfg) (i : Nat) : Bool :=
  if i < oCsN L D then (unary (L + 1) c.pc).getD i false
  else if i < oCs L D then (unary (D + 1) c.cs.length).getD (i - oCsN L D) false
  else if i < oRd L D then (stackField D L c.cs).getD (i - oCs L D) false
  else if i < oWrd L D then (unary (L + 1) c.st.read).getD (i - oRd L D) false
  else if i < oFl L D then (unary (L + 1) c.st.wread).getD (i - oWrd L D) false
  else if i < oInp L D then [c.st.out, c.st.flag, c.st.acc].getD (i - oFl L D) false
  else if i < oWit L D then (dataField L c.st.input).getD (i - oInp L D) false
  else if i < oAux L D then (dataField L c.st.wit).getD (i - oWit L D) false
  else if i < cfgLen L D then (dataField L c.st.aux).getD (i - oAux L D) false
  else false

/-- La configuración como vector de bits de longitud `cfgLen L D`. -/
def encCfg (L D : Nat) (c : Cfg) : Word := (List.range (cfgLen L D)).map (encBit L D c)

theorem encCfg_length (L D : Nat) (c : Cfg) : (encCfg L D c).length = cfgLen L D := by
  simp [encCfg]

theorem encCfg_getD {L D : Nat} {c : Cfg} {i : Nat} (hi : i < cfgLen L D) :
    (encCfg L D c).getD i false = encBit L D c i := by
  rw [encCfg, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-! ### Lectura por campos -/

theorem encCfg_pc {L D : Nat} {c : Cfg} {i : Nat} (hi : i < L + 1) :
    (encCfg L D c).getD i false = decide (i < c.pc) := by
  have hlt : i < cfgLen L D := by
    have h1 : i < oCsN L D := hi
    have h2 := le_cfgLen_oCsN L D
    omega
  rw [encCfg_getD hlt]
  simp only [encBit, ite_eq_left (show i < oCsN L D from hi)]
  exact unary_getD hi

theorem encCfg_csN {L D : Nat} {c : Cfg} {i : Nat} (hi : i < D + 1) :
    (encCfg L D c).getD (oCsN L D + i) false = decide (i < c.cs.length) := by
  have h0 : ¬ (oCsN L D + i < oCsN L D) := by omega
  have h1 : oCsN L D + i < oCs L D := by simp only [oCsN, oCs]; omega
  have hlt : oCsN L D + i < cfgLen L D := by
    have h2 := le_cfgLen_oCs L D
    omega
  rw [encCfg_getD hlt]
  simp only [encBit, ite_eq_right h0, ite_eq_left h1]
  have e : oCsN L D + i - oCsN L D = i := by omega
  rw [e]
  exact unary_getD hi

/-- La celda `j` de la pila ocupa `L+1` bits a partir de `oCs + j*(L+1)`. -/
theorem encCfg_stack {L D : Nat} {c : Cfg} {j i : Nat} (hcs : c.cs.length ≤ D)
    (hj : j < D) (hi : i < L + 1) :
    (encCfg L D c).getD (oCs L D + (j * (L + 1) + i)) false
      = decide (i < c.cs.getD j 0) := by
  have h0 : ¬ (oCs L D + (j * (L + 1) + i) < oCsN L D) := by
    have h := offsets_lt L D
    omega
  have h1 : ¬ (oCs L D + (j * (L + 1) + i) < oCs L D) := by omega
  have hlt : j * (L + 1) + i < D * (L + 1) := by
    have h3 : (j + 1) * (L + 1) ≤ D * (L + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : j * (L + 1) + (L + 1) = (j + 1) * (L + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : oCs L D + (j * (L + 1) + i) < oRd L D := by
    have hrd : oRd L D = oCs L D + D * (L + 1) := rfl
    omega
  have h3 : oCs L D + (j * (L + 1) + i) < cfgLen L D := by
    have h4 := le_cfgLen_oRd L D
    omega
  rw [encCfg_getD h3]
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
  have e : oCs L D + (j * (L + 1) + i) - oCs L D = j * (L + 1) + i := by omega
  rw [e]
  exact stackField_getD c.cs D j i hcs hj hi

theorem encCfg_rd {L D : Nat} {c : Cfg} {i : Nat} (hi : i < L + 1) :
    (encCfg L D c).getD (oRd L D + i) false = decide (i < c.st.read) := by
  have h := offsets_lt L D
  have hlt : oRd L D + i < cfgLen L D := by
    have h2 : oRd L D + i < oWrd L D := by rw [oWrd_eq]; omega
    have h3 := le_cfgLen_oRd L D
    omega
  rw [encCfg_getD hlt]
  have h0 : ¬ (oRd L D + i < oCsN L D) := by omega
  have h1 : ¬ (oRd L D + i < oCs L D) := by omega
  have h2 : ¬ (oRd L D + i < oRd L D) := by omega
  have h3 : oRd L D + i < oWrd L D := by rw [oWrd_eq]; omega
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  have e : oRd L D + i - oRd L D = i := by omega
  rw [e]
  exact unary_getD hi

theorem encCfg_wrd {L D : Nat} {c : Cfg} {i : Nat} (hi : i < L + 1) :
    (encCfg L D c).getD (oWrd L D + i) false = decide (i < c.st.wread) := by
  have h := offsets_lt L D
  have hlt : oWrd L D + i < cfgLen L D := by
    have h2 : oWrd L D + i < oFl L D := by rw [oFl_eq]; omega
    have h3 := le_cfgLen_oWrd L D
    omega
  rw [encCfg_getD hlt]
  have h0 : ¬ (oWrd L D + i < oCsN L D) := by omega
  have h1 : ¬ (oWrd L D + i < oCs L D) := by omega
  have h2 : ¬ (oWrd L D + i < oRd L D) := by omega
  have h3 : ¬ (oWrd L D + i < oWrd L D) := by omega
  have h4 : oWrd L D + i < oFl L D := by rw [oFl_eq]; omega
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
  have e : oWrd L D + i - oWrd L D = i := by omega
  rw [e]
  exact unary_getD hi

theorem encCfg_flags {L D : Nat} {c : Cfg} {t : Nat} (ht : t < 3) :
    (encCfg L D c).getD (oFl L D + t) false
      = [c.st.out, c.st.flag, c.st.acc].getD t false := by
  have h := offsets_lt L D
  have hlt : oFl L D + t < cfgLen L D := by
    have h2 : oFl L D + t < oInp L D := by rw [oInp_eq]; omega
    have h3 := le_cfgLen_oInp L D
    omega
  rw [encCfg_getD hlt]
  have h0 : ¬ (oFl L D + t < oCsN L D) := by omega
  have h1 : ¬ (oFl L D + t < oCs L D) := by omega
  have h2 : ¬ (oFl L D + t < oRd L D) := by omega
  have h3 : ¬ (oFl L D + t < oWrd L D) := by omega
  have h4 : ¬ (oFl L D + t < oFl L D) := by omega
  have h5 : oFl L D + t < oInp L D := by rw [oInp_eq]; omega
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
  have e : oFl L D + t - oFl L D = t := by omega
  rw [e]

theorem encCfg_out {L D : Nat} {c : Cfg} :
    (encCfg L D c).getD (oFl L D) false = c.st.out := encCfg_flags (t := 0) (by omega)

theorem encCfg_flag {L D : Nat} {c : Cfg} :
    (encCfg L D c).getD (oFl L D + 1) false = c.st.flag := encCfg_flags (t := 1) (by omega)

theorem encCfg_acc {L D : Nat} {c : Cfg} :
    (encCfg L D c).getD (oFl L D + 2) false = c.st.acc := encCfg_flags (t := 2) (by omega)

/-! ### Los tres campos de cinta -/

theorem encCfg_inp_len {L D : Nat} {c : Cfg} {i : Nat} (hi : i < L + 1) :
    (encCfg L D c).getD (oInp L D + i) false = decide (i < c.st.input.length) := by
  have h := offsets_lt L D
  have hlt : oInp L D + i < cfgLen L D := by
    have h2 : oInp L D + i < oWit L D := by rw [oWit_eq]; omega
    have h3 := le_cfgLen_oInp L D
    omega
  rw [encCfg_getD hlt]
  have h0 : ¬ (oInp L D + i < oCsN L D) := by omega
  have h1 : ¬ (oInp L D + i < oCs L D) := by omega
  have h2 : ¬ (oInp L D + i < oRd L D) := by omega
  have h3 : ¬ (oInp L D + i < oWrd L D) := by omega
  have h4 : ¬ (oInp L D + i < oFl L D) := by omega
  have h5 : ¬ (oInp L D + i < oInp L D) := by omega
  have h6 : oInp L D + i < oWit L D := by rw [oWit_eq]; omega
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left h6]
  have e : oInp L D + i - oInp L D = i := by omega
  rw [e]
  exact dataField_getD_len hi

theorem encCfg_inp_bit {L D : Nat} {c : Cfg} {i : Nat} (hi : i < L) :
    (encCfg L D c).getD (oInp L D + (L + 1) + i) false = c.st.input.getD i false := by
  have h := offsets_lt L D
  have hlt : oInp L D + (L + 1) + i < cfgLen L D := by
    have h2 : oInp L D + (L + 1) + i < oWit L D := by rw [oWit_eq]; omega
    have h3 := le_cfgLen_oInp L D
    omega
  rw [encCfg_getD hlt]
  have h0 : ¬ (oInp L D + (L + 1) + i < oCsN L D) := by omega
  have h1 : ¬ (oInp L D + (L + 1) + i < oCs L D) := by omega
  have h2 : ¬ (oInp L D + (L + 1) + i < oRd L D) := by omega
  have h3 : ¬ (oInp L D + (L + 1) + i < oWrd L D) := by omega
  have h4 : ¬ (oInp L D + (L + 1) + i < oFl L D) := by omega
  have h5 : ¬ (oInp L D + (L + 1) + i < oInp L D) := by omega
  have h6 : oInp L D + (L + 1) + i < oWit L D := by rw [oWit_eq]; omega
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left h6]
  have e : oInp L D + (L + 1) + i - oInp L D = L + 1 + i := by omega
  rw [e]
  exact dataField_getD_bit i

theorem encCfg_wit_len {L D : Nat} {c : Cfg} {i : Nat} (hi : i < L + 1) :
    (encCfg L D c).getD (oWit L D + i) false = decide (i < c.st.wit.length) := by
  have h := offsets_lt L D
  have hlt : oWit L D + i < cfgLen L D := by
    have h2 : oWit L D + i < oAux L D := by rw [oAux_eq]; omega
    have h3 := le_cfgLen_oWit L D
    omega
  rw [encCfg_getD hlt]
  have h0 : ¬ (oWit L D + i < oCsN L D) := by omega
  have h1 : ¬ (oWit L D + i < oCs L D) := by omega
  have h2 : ¬ (oWit L D + i < oRd L D) := by omega
  have h3 : ¬ (oWit L D + i < oWrd L D) := by omega
  have h4 : ¬ (oWit L D + i < oFl L D) := by omega
  have h5 : ¬ (oWit L D + i < oInp L D) := by omega
  have h6 : ¬ (oWit L D + i < oWit L D) := by omega
  have h7 : oWit L D + i < oAux L D := by rw [oAux_eq]; omega
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_left h7]
  have e : oWit L D + i - oWit L D = i := by omega
  rw [e]
  exact dataField_getD_len hi

theorem encCfg_wit_bit {L D : Nat} {c : Cfg} {i : Nat} (hi : i < L) :
    (encCfg L D c).getD (oWit L D + (L + 1) + i) false = c.st.wit.getD i false := by
  have h := offsets_lt L D
  have hlt : oWit L D + (L + 1) + i < cfgLen L D := by
    have h2 : oWit L D + (L + 1) + i < oAux L D := by rw [oAux_eq]; omega
    have h3 := le_cfgLen_oWit L D
    omega
  rw [encCfg_getD hlt]
  have h0 : ¬ (oWit L D + (L + 1) + i < oCsN L D) := by omega
  have h1 : ¬ (oWit L D + (L + 1) + i < oCs L D) := by omega
  have h2 : ¬ (oWit L D + (L + 1) + i < oRd L D) := by omega
  have h3 : ¬ (oWit L D + (L + 1) + i < oWrd L D) := by omega
  have h4 : ¬ (oWit L D + (L + 1) + i < oFl L D) := by omega
  have h5 : ¬ (oWit L D + (L + 1) + i < oInp L D) := by omega
  have h6 : ¬ (oWit L D + (L + 1) + i < oWit L D) := by omega
  have h7 : oWit L D + (L + 1) + i < oAux L D := by rw [oAux_eq]; omega
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_left h7]
  have e : oWit L D + (L + 1) + i - oWit L D = L + 1 + i := by omega
  rw [e]
  exact dataField_getD_bit i

theorem encCfg_aux_len {L D : Nat} {c : Cfg} {i : Nat} (hi : i < L + 1) :
    (encCfg L D c).getD (oAux L D + i) false = decide (i < c.st.aux.length) := by
  have h := offsets_lt L D
  have hlt : oAux L D + i < cfgLen L D := by rw [cfgLen_eq]; omega
  rw [encCfg_getD hlt]
  have h0 : ¬ (oAux L D + i < oCsN L D) := by omega
  have h1 : ¬ (oAux L D + i < oCs L D) := by omega
  have h2 : ¬ (oAux L D + i < oRd L D) := by omega
  have h3 : ¬ (oAux L D + i < oWrd L D) := by omega
  have h4 : ¬ (oAux L D + i < oFl L D) := by omega
  have h5 : ¬ (oAux L D + i < oInp L D) := by omega
  have h6 : ¬ (oAux L D + i < oWit L D) := by omega
  have h7 : ¬ (oAux L D + i < oAux L D) := by omega
  have h8 : oAux L D + i < cfgLen L D := by omega
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_left h8]
  have e : oAux L D + i - oAux L D = i := by omega
  rw [e]
  exact dataField_getD_len hi

theorem encCfg_aux_bit {L D : Nat} {c : Cfg} {i : Nat} (hi : i < L) :
    (encCfg L D c).getD (oAux L D + (L + 1) + i) false = c.st.aux.getD i false := by
  have h := offsets_lt L D
  have hlt : oAux L D + (L + 1) + i < cfgLen L D := by rw [cfgLen_eq]; omega
  rw [encCfg_getD hlt]
  have h0 : ¬ (oAux L D + (L + 1) + i < oCsN L D) := by omega
  have h1 : ¬ (oAux L D + (L + 1) + i < oCs L D) := by omega
  have h2 : ¬ (oAux L D + (L + 1) + i < oRd L D) := by omega
  have h3 : ¬ (oAux L D + (L + 1) + i < oWrd L D) := by omega
  have h4 : ¬ (oAux L D + (L + 1) + i < oFl L D) := by omega
  have h5 : ¬ (oAux L D + (L + 1) + i < oInp L D) := by omega
  have h6 : ¬ (oAux L D + (L + 1) + i < oWit L D) := by omega
  have h7 : ¬ (oAux L D + (L + 1) + i < oAux L D) := by omega
  have h8 : oAux L D + (L + 1) + i < cfgLen L D := by omega
  simp only [encBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_left h8]
  have e : oAux L D + (L + 1) + i - oAux L D = L + 1 + i := by omega
  rw [e]
  exact dataField_getD_bit i

/-! ## El decodificador -/

/-- Decodifica un campo unario de `m` bits que empieza en `off` (cuenta sus bits `true`). -/
def decUnaryAt (m off : Nat) (v : Word) : Nat :=
  (List.range m).countP (fun i => v.getD (off + i) false)

theorem decUnaryAt_eq {m off k : Nat} {v : Word}
    (h : ∀ i, i < m → v.getD (off + i) false = decide (i < k)) :
    decUnaryAt m off v = Nat.min m k := by
  unfold decUnaryAt
  rw [countP_congr_range m _ _ (fun i hi => h i hi)]
  exact countP_range_lt m k

/-- Reconstruye una configuración de su vector de bits. -/
def decCfg (L D : Nat) (v : Word) : Cfg :=
  { pc := decUnaryAt (L + 1) (oPc L D) v
    cs := ((List.range D).map
        (fun j => decUnaryAt (L + 1) (oCs L D + j * (L + 1)) v)).take
        (decUnaryAt (D + 1) (oCsN L D) v)
    st :=
      { input := readBits (decUnaryAt (L + 1) (oInp L D) v) (oInp L D + (L + 1)) v
        read := decUnaryAt (L + 1) (oRd L D) v
        wit := readBits (decUnaryAt (L + 1) (oWit L D) v) (oWit L D + (L + 1)) v
        wread := decUnaryAt (L + 1) (oWrd L D) v
        aux := readBits (decUnaryAt (L + 1) (oAux L D) v) (oAux L D + (L + 1)) v
        out := v.getD (oFl L D) false
        flag := v.getD (oFl L D + 1) false
        acc := v.getD (oFl L D + 2) false } }

/-- `(range D).map (fun j => cs.getD j 0) = cs ++ zeros`. -/
theorem range_map_getD : (cs : List Nat) → (D : Nat) → cs.length ≤ D →
    (List.range D).map (fun j => cs.getD j 0) = cs ++ List.replicate (D - cs.length) 0
  | [], D, _ => by
      show (List.range D).map (fun j => ([] : List Nat).getD j 0)
        = [] ++ List.replicate (D - 0) 0
      rw [List.nil_append]
      have h : (fun j => ([] : List Nat).getD j 0) = (fun _ => 0) := by
        funext j
        rw [List.getD_eq_getElem?_getD, List.getElem?_nil]
        rfl
      rw [h, List.map_const', List.length_range]
      rfl
  | k :: rest, D, h => by
      cases D with
      | zero => simp at h
      | succ D' =>
          have h' : rest.length ≤ D' := by simp at h; omega
          show (List.range (D' + 1)).map (fun j => (k :: rest).getD j 0)
            = (k :: rest) ++ List.replicate (D' + 1 - (rest.length + 1)) 0
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          have hfun : (fun j => (k :: rest).getD j 0) ∘ Nat.succ = (fun j => rest.getD j 0) := by
            funext j
            exact List.getD_cons_succ
          rw [hfun, range_map_getD rest D' h']
          have e : D' + 1 - (rest.length + 1) = D' - rest.length := by omega
          rw [e]
          rfl

theorem getD_le_of_mem_le {cs : List Nat} {L : Nat} (h : ∀ k ∈ cs, k ≤ L) :
    (j : Nat) → cs.getD j 0 ≤ L
  | 0 => by
      cases cs with
      | nil => exact Nat.zero_le _
      | cons k rest => exact h k (by simp)
  | j + 1 => by
      cases cs with
      | nil => exact Nat.zero_le _
      | cons k rest =>
          exact getD_le_of_mem_le (fun x hx => h x (by simp [hx])) j

theorem decPc_enc {L D : Nat} {c : Cfg} (h : c.pc ≤ L) :
    decUnaryAt (L + 1) (oPc L D) (encCfg L D c) = c.pc := by
  have hb : ∀ i, i < L + 1 → (encCfg L D c).getD (oPc L D + i) false = decide (i < c.pc) := by
    intro i hi
    have e : oPc L D + i = i := by simp only [oPc]; omega
    rw [e]
    exact encCfg_pc hi
  rw [decUnaryAt_eq hb]
  exact Nat.min_eq_right (by omega)

theorem decCsLen_enc {L D : Nat} {c : Cfg} (h : c.cs.length ≤ D) :
    decUnaryAt (D + 1) (oCsN L D) (encCfg L D c) = c.cs.length := by
  have hb : ∀ i, i < D + 1 → (encCfg L D c).getD (oCsN L D + i) false
      = decide (i < c.cs.length) := fun i hi => encCfg_csN hi
  rw [decUnaryAt_eq hb]
  exact Nat.min_eq_right (by omega)

theorem decCell_enc {L D : Nat} {c : Cfg} (hcs : c.cs.length ≤ D)
    (hmem : ∀ k ∈ c.cs, k ≤ L) {j : Nat} (hj : j < D) :
    decUnaryAt (L + 1) (oCs L D + j * (L + 1)) (encCfg L D c) = c.cs.getD j 0 := by
  have hb : ∀ i, i < L + 1 → (encCfg L D c).getD (oCs L D + j * (L + 1) + i) false
      = decide (i < c.cs.getD j 0) := by
    intro i hi
    have e : oCs L D + j * (L + 1) + i = oCs L D + (j * (L + 1) + i) := by omega
    rw [e]
    exact encCfg_stack hcs hj hi
  rw [decUnaryAt_eq hb]
  exact Nat.min_eq_right (a := L + 1) (b := c.cs.getD j 0)
    (by have h := getD_le_of_mem_le hmem j; omega)

theorem decCells_enc {L D : Nat} {c : Cfg} (hcs : c.cs.length ≤ D)
    (hmem : ∀ k ∈ c.cs, k ≤ L) :
    (List.range D).map
        (fun j => decUnaryAt (L + 1) (oCs L D + j * (L + 1)) (encCfg L D c))
      = c.cs ++ List.replicate (D - c.cs.length) 0 := by
  have h1 : (List.range D).map
      (fun j => decUnaryAt (L + 1) (oCs L D + j * (L + 1)) (encCfg L D c))
      = (List.range D).map (fun j => c.cs.getD j 0) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact decCell_enc hcs hmem hj
  rw [h1, range_map_getD c.cs D hcs]

theorem decCs_enc {L D : Nat} {c : Cfg} (hcs : c.cs.length ≤ D)
    (hmem : ∀ k ∈ c.cs, k ≤ L) :
    ((List.range D).map
        (fun j => decUnaryAt (L + 1) (oCs L D + j * (L + 1)) (encCfg L D c))).take
        (decUnaryAt (D + 1) (oCsN L D) (encCfg L D c)) = c.cs := by
  rw [decCsLen_enc hcs, decCells_enc hcs hmem,
    List.take_append_of_le_length (Nat.le_refl c.cs.length),
    List.take_of_length_le (Nat.le_refl c.cs.length)]

/-- Lectura de un campo de datos: `readBits (longitud unaria) off` reconstruye la cinta. -/
theorem decData_enc {L D : Nat} {c : Cfg} {w : Word} {off : Nat} (hw : w.length ≤ L)
    (hlen : ∀ i, i < L + 1 → (encCfg L D c).getD (off + i) false = decide (i < w.length))
    (hbit : ∀ i, i < L → (encCfg L D c).getD (off + (L + 1) + i) false = w.getD i false) :
    readBits (decUnaryAt (L + 1) off (encCfg L D c)) (off + (L + 1)) (encCfg L D c) = w := by
  have hlen' : decUnaryAt (L + 1) off (encCfg L D c) = w.length := by
    rw [decUnaryAt_eq hlen]
    exact Nat.min_eq_right (by omega)
  rw [hlen']
  refine (readBits_congr (o1 := off + (L + 1)) (o2 := 0) ?_).trans (readBits_self w)
  intro i hi
  rw [Nat.zero_add]
  exact hbit i (by omega)

theorem decInp_enc {L D : Nat} {c : Cfg} (h : c.st.input.length ≤ L) :
    readBits (decUnaryAt (L + 1) (oInp L D) (encCfg L D c)) (oInp L D + (L + 1))
      (encCfg L D c) = c.st.input :=
  decData_enc h (fun _ hi => encCfg_inp_len hi) (fun _ hi => encCfg_inp_bit hi)

theorem decWit_enc {L D : Nat} {c : Cfg} (h : c.st.wit.length ≤ L) :
    readBits (decUnaryAt (L + 1) (oWit L D) (encCfg L D c)) (oWit L D + (L + 1))
      (encCfg L D c) = c.st.wit :=
  decData_enc h (fun _ hi => encCfg_wit_len hi) (fun _ hi => encCfg_wit_bit hi)

theorem decAux_enc {L D : Nat} {c : Cfg} (h : c.st.aux.length ≤ L) :
    readBits (decUnaryAt (L + 1) (oAux L D) (encCfg L D c)) (oAux L D + (L + 1))
      (encCfg L D c) = c.st.aux :=
  decData_enc h (fun _ hi => encCfg_aux_len hi) (fun _ hi => encCfg_aux_bit hi)

theorem decRd_enc {L D : Nat} {c : Cfg} (h : c.st.read ≤ L) :
    decUnaryAt (L + 1) (oRd L D) (encCfg L D c) = c.st.read := by
  have hb : ∀ i, i < L + 1 → (encCfg L D c).getD (oRd L D + i) false
      = decide (i < c.st.read) := fun i hi => encCfg_rd hi
  rw [decUnaryAt_eq hb]
  exact Nat.min_eq_right (by omega)

theorem decWrd_enc {L D : Nat} {c : Cfg} (h : c.st.wread ≤ L) :
    decUnaryAt (L + 1) (oWrd L D) (encCfg L D c) = c.st.wread := by
  have hb : ∀ i, i < L + 1 → (encCfg L D c).getD (oWrd L D + i) false
      = decide (i < c.st.wread) := fun i hi => encCfg_wrd hi
  rw [decUnaryAt_eq hb]
  exact Nat.min_eq_right (by omega)

/-- **La decodificación recupera la configuración**: la codificación es exacta. -/
theorem decCfg_enc {L D : Nat} {c : Cfg} (h : WF L D c) :
    decCfg L D (encCfg L D c) = c := by
  obtain ⟨pc, cs, st⟩ := c
  obtain ⟨inp, rd, wt, wr, ax, ou, fl, ac⟩ := st
  obtain ⟨hpc, hcs, hmem, hrd, hwr, hinp, hwt, hax⟩ := h
  simp only [decCfg, Cfg.mk.injEq, St.mk.injEq]
  exact ⟨decPc_enc hpc, decCs_enc hcs hmem, decInp_enc hinp, decRd_enc hrd, decWit_enc hwt,
    decWrd_enc hwr, decAux_enc hax, encCfg_out, encCfg_flag, encCfg_acc⟩

/-- **Inyectividad** de la codificación sobre configuraciones bien formadas. -/
theorem encCfg_inj {L D : Nat} {c₁ c₂ : Cfg} (h₁ : WF L D c₁) (h₂ : WF L D c₂)
    (he : encCfg L D c₁ = encCfg L D c₂) : c₁ = c₂ := by
  have e1 := decCfg_enc h₁
  have e2 := decCfg_enc h₂
  rw [← e1, ← e2, he]

/-! ## Paso de la máquina plana sobre configuraciones -/

/-- Empaqueta `(pc, cs)` y el estado en una configuración. -/
def packCfg (c : Nat × List Nat) (s : St) : Cfg := ⟨c.1, c.2, s⟩

/-- Paso **puro** de la máquina plana: aplica `istep` sin absorber. -/
def stepPure (code : Nat → Instr) (c : Cfg) : Cfg :=
  ⟨(istep code c.pc c.cs c.st).1.1, (istep code c.pc c.cs c.st).1.2,
    (istep code c.pc c.cs c.st).2.1⟩

/-- Paso con absorción: en `pc = endPc` la configuración queda fija (así el tableau
puede repetir filas tras detenerse). -/
def stepCfg (code : Nat → Instr) (endPc : Nat) (c : Cfg) : Cfg :=
  if c.pc = endPc then c else stepPure code c

/-- Iteración de una función sobre configuraciones. -/
def citer : Nat → (Cfg → Cfg) → Cfg → Cfg
  | 0, _, c => c
  | k + 1, f, c => citer k f (f c)

/-- Inversión de un paso de `ReachI`: un alcance de `n+1` pasos es un paso más un alcance
de `n` pasos. -/
theorem reachI_succ_imp {code : Nat → Instr} {lo hi n : Nat} {c : Nat × List Nat} {s : St}
    {c' : Nat × List Nat} {s' : St} (h : ReachI code lo hi (n + 1) c s c' s') :
    ∃ (c1 : Nat × List Nat) (s1 : St) (k1 : Nat),
      lo ≤ c.1 ∧ c.1 < hi ∧ istep code c.1 c.2 s = (c1, s1, k1) ∧ lo ≤ c1.1 ∧ c1.1 ≤ hi
        ∧ ReachI code lo hi n c1 s1 c' s' := by
  cases h with
  | step hlo hlt histep hlo1 hle1 hrest =>
      exact ⟨_, _, _, hlo, hlt, histep, hlo1, hle1, hrest⟩

/-- Paso de `stepCfg` sobre `packCfg` cuando `istep` no absorbe. -/
theorem stepCfg_pack {code : Nat → Instr} {endPc : Nat} {pc : Nat} {cs : List Nat} {s : St}
    {c1 : Nat × List Nat} {s1 : St} {k1 : Nat}
    (histep : istep code pc cs s = (c1, s1, k1)) (hne : ¬ (pc = endPc)) :
    stepCfg code endPc (packCfg (pc, cs) s) = packCfg c1 s1 := by
  rw [stepCfg]
  rw [show (packCfg (pc, cs) s).pc = pc from rfl]
  rw [ite_eq_right hne]
  simp only [stepPure, packCfg]
  rw [show istep code pc cs s = (c1, s1, k1) from histep]

/-- **`ReachI` es la iteración de `stepCfg`**: si el rango de la ejecución no alcanza
`endPc` (`hi ≤ endPc`), la configuración alcanzada en `n` pasos es exactamente
`citer n (stepCfg code endPc)`. -/
theorem reachI_stepCfg {code : Nat → Instr} {endPc lo hi : Nat} (hhi : hi ≤ endPc) :
    ∀ (n : Nat) {c : Nat × List Nat} {s : St} {c' : Nat × List Nat} {s' : St},
      ReachI code lo hi n c s c' s' →
      citer n (stepCfg code endPc) (packCfg c s) = packCfg c' s'
  | 0, _, _, _, _, h => by
      cases h
      rfl
  | n + 1, c, s, c', s', h => by
      obtain ⟨c1, s1, k1, hlo, hlt, histep, hlo1, hle1, hrest⟩ := reachI_succ_imp h
      obtain ⟨pc, cs⟩ := c
      obtain ⟨pc1, cs1⟩ := c1
      have hne : ¬ (pc = endPc) := by omega
      have hstep : stepCfg code endPc (packCfg (pc, cs) s) = packCfg (pc1, cs1) s1 :=
        stepCfg_pack histep hne
      show citer n (stepCfg code endPc) (stepCfg code endPc (packCfg (pc, cs) s))
        = packCfg c' s'
      rw [hstep]
      exact reachI_stepCfg hhi n hrest

/-! ## Buena formación: consecuencias -/

/-- La cota de tamaño `L0` implica las cotas de las tres cintas y los cursores. -/
theorem wf_of_L0 {L D : Nat} {c : Cfg} (hpc : c.pc ≤ L) (hd : c.cs.length ≤ D)
    (hmem : ∀ k ∈ c.cs, k ≤ L) (hL : L0 c.st ≤ L) : WF L D c :=
  ⟨hpc, hd, hmem, by have := L0_ge_read c.st; omega, by have := L0_ge_wread c.st; omega,
    by have := L0_ge_input c.st; omega, by have := L0_ge_wit c.st; omega,
    by have := L0_ge_aux c.st; omega⟩

/-- La configuración inicial es bien formada si las cintas caben en `L`. -/
theorem wf_initCfg {L D : Nat} {x w : Word} (hx : x.length ≤ L) (hw : w.length ≤ L) :
    WF L D (initCfg (initSt x w)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 ≤ L; omega
  · show ([] : Word).length ≤ D; simp
  · intro k hk; cases hk
  · show 0 ≤ L; omega
  · show 0 ≤ L; omega
  · show x.length ≤ L; exact hx
  · show w.length ≤ L; exact hw
  · show ([] : Word).length ≤ L; simp

/-- Con `pc = endPc` el paso queda absorbido. -/
theorem stepCfg_absorb {code : Nat → Instr} {endPc : Nat} {c : Cfg} (h : c.pc = endPc) :
    stepCfg code endPc c = c := by
  show (if c.pc = endPc then c else stepPure code c) = c
  rw [ite_eq_left h]

/-! ## Ejemplos -/

/-- Configuración de juguete para los ejemplos (`L = 2`, `D = 1`). -/
def exCfg : Cfg :=
  { pc := 1, cs := [2],
    st := { input := [true], read := 1, wit := [], wread := 0, aux := [false, true],
            out := true, flag := false, acc := true } }

example : WF 2 1 exCfg := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  intro k hk
  simp only [exCfg, List.mem_singleton] at hk
  omega

example : cfgLen 2 1 = 32 := by decide

example : (encCfg 2 1 exCfg).length = 32 := by decide

example : decCfg 2 1 (encCfg 2 1 exCfg) = exCfg := by decide

/-- El primer bit del campo `input` es la longitud en unario (`|input| = 1`). -/
example : (encCfg 2 1 exCfg).getD (oInp 2 1) false = true := by decide

/-- El contenido de `input` empieza en `oInp + (L+1)`: su único bit es `true`. -/
example : (encCfg 2 1 exCfg).getD (oInp 2 1 + 3) false = true := by decide

/-- La pila ocupa `D·(L+1)` bits: su celda 0 lleva `2` en unario (`[true, true, false]`). -/
example : (encCfg 2 1 exCfg).getD (oCs 2 1) false = true := by decide

example : (encCfg 2 1 exCfg).getD (oCs 2 1 + 1) false = true := by decide

example : (encCfg 2 1 exCfg).getD (oCs 2 1 + 2) false = false := by decide

end Riveros.Cx
