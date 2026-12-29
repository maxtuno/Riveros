import Riveros.CubeDiff

open Riveros.SAT

/-- Imprime un patrón como cadena de `-` (libre), `0`, `1`. -/
def patStr {n : Nat} (p : Fin n → Option Bool) : String :=
  String.join ((List.finRange n).map (fun i =>
    match p i with
    | none => "-"
    | some true => "1"
    | some false => "0"))

def showFamily {n : Nat} (U : List (Fin n → Option Bool)) : String :=
  String.join (((List.finRange U.length).map (fun k => (patStr (U.get ⟨k, by omega⟩)) ++ "; ")))

#eval showFamily (cubeDiff 3 (fun _ => none) (fun i => if i = 0 then some false else none))
-- esperado: "1--; "

#eval showFamily (cubeDiff 3 (fun _ => none) (fun _ => some false))
-- esperado: "1--; 01-; 001; " (3 cubos, |supp(r)\supp(p)| = 3)

#eval (cubeDiff 3 (fun _ => none) (fun _ => some false)).length
-- esperado: 3

#eval showFamily (cubeDiff 2 (fun i => if i = 0 then some true else none)
                              (fun i => if i = 1 then some true else none))
-- p fija x1=1, r fija x2=1: candidato i=1 → "11; "

#eval showFamily (cubeDiff 2 (fun _ => none) (fun _ => none))
-- p libre, r libre: cubeSubset p r cierto → []

#eval (cubeDiff 2 (fun i => if i = 0 then some false else none)
                  (fun i => if i = 0 then some true else none)).length
-- incompatible (x1=0 vs x1=1): devuelve [p], length 1

example : (cubeDiff 3 (fun _ => none) (fun i => if i = 0 then some false else none)).length = 1 := by
  decide

example : (cubeDiff 2 (fun _ => none) (fun _ => some false)).length = 2 := by decide
