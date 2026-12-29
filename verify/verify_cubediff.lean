import Riveros.CubeDiff

/-!
# Verificación computacional de `cubeDiff` (Alg. 1, Lema 3.2, Teo. 4.1)

Convención: `none` = coordenada libre.

1. `sweepAll n`: para TODOS los pares `(p, r)` de patrones de aridad `n` (3^{2n} pares)
   se comprueba, con la familia `U = cubeDiff n p r`:
   - cobertura exacta: `∀ a, a ∈ Q(p) \ Q(r) ↔ a ∈ algún cubo de U`;
   - disjunción: ningún punto está en más de un cubo de `U`.
2. `sweepBound n`: para los pares compatibles (`compatible p r = true`), la cota de
   tamaño `|U| ≤ diffCount n p r = |supp(r) \ supp(p)|` (Lema 3.2).
3. Sin la hipótesis de compatibilidad la cota puede fallar (se muestra el caso n = 1,
   `p` fija `x1 = 0`, `r` fija `x1 = 1`: `|U| = 1` y `diffCount = 0`).

Se ejecuta con `lake env lean verify\verify_cubediff.lean` (usa `#eval`, compilador).
-/

open Riveros.SAT

/-- Patrón a partir de una lista de `n` valores. -/
def patOfList {n : Nat} (l : List (Option Bool)) : Fin n → Option Bool :=
  fun i => l.getD i.val none

/-- Todos los patrones de aridad `n` (3^n). -/
def allPats : (n : Nat) → List (List (Option Bool))
  | 0 => [[]]
  | n + 1 =>
      (allPats n).map (fun l => none :: l)
        ++ (allPats n).map (fun l => some false :: l)
        ++ (allPats n).map (fun l => some true :: l)

/-- Cobertura exacta de `Q(p) \ Q(r)` por `U`. -/
def coversCheck (n : Nat) (U : List (Fin n → Option Bool))
    (p r : Fin n → Option Bool) : Bool :=
  (allAssignments n).all (fun a =>
    (inCube p a && !inCube r a) == (U.any (fun d => inCube d a)))

/-- Disjunción: cada punto está en a lo sumo un cubo de `U`. -/
def disjointCheck (n : Nat) (U : List (Fin n → Option Bool)) : Bool :=
  (allAssignments n).all (fun a => decide ((U.filter (fun d => inCube d a)).length ≤ 1))

/-- Todos los pares `(p, r)` de aridad `n`. -/
def allPairs (n : Nat) : List ((Fin n → Option Bool) × (Fin n → Option Bool)) :=
  let pats := allPats n
  pats.flatMap (fun lp => pats.map (fun lr => (patOfList lp, patOfList lr)))

/-- Barrido total (incondicional): cobertura y disjunción. `(pares, fallos)`. -/
def sweepAll (n : Nat) : Nat × Nat :=
  let pairs := allPairs n
  let ok := pairs.all (fun pr =>
    let U := cubeDiff n pr.1 pr.2
    coversCheck n U pr.1 pr.2 && disjointCheck n U)
  (pairs.length, if ok then 0 else 1)

/-- Barrido de la cota (pares compatibles). `(pares compatibles, fallos)`. -/
def sweepBound (n : Nat) : Nat × Nat :=
  let compat := (allPairs n).filter (fun pr => compatible pr.1 pr.2)
  let ok := compat.all (fun pr =>
    decide ((cubeDiff n pr.1 pr.2).length ≤ diffCount n pr.1 pr.2))
  (compat.length, if ok then 0 else 1)

-- (pares totales, fallos): 9, 81, 729, 6561
#eval sweepAll 1
#eval sweepAll 2
#eval sweepAll 3
#eval sweepAll 4

-- (pares compatibles, fallos): 7, 49, 343, 2401
#eval sweepBound 1
#eval sweepBound 2
#eval sweepBound 3
#eval sweepBound 4

-- La cota sin compatibilidad puede fallar: n = 1, p fija x1 = 0, r fija x1 = 1
#eval ((cubeDiff 1 (fun _ => some false) (fun _ => some true)).length,
       diffCount 1 (fun _ => some false) (fun _ => some true))

-- Familia emitida para casos concretos (n = 3)
def patStr {n : Nat} (p : Fin n → Option Bool) : String :=
  String.join ((List.finRange n).map (fun i =>
    match p i with
    | none => "-"
    | some true => "1"
    | some false => "0"))

def showFamily {n : Nat} : List (Fin n → Option Bool) → String
  | [] => ""
  | d :: t => patStr d ++ "; " ++ showFamily t

#eval showFamily (cubeDiff 3 (fun _ => none) (fun i => if i = 0 then some false else none))
#eval showFamily (cubeDiff 3 (fun _ => none) (fun _ => some false))
#eval showFamily (cubeDiff 1 (fun _ => some false) (fun _ => some true))
