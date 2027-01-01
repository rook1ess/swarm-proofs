module
public import Swarm.Certificate
meta import Swarm.Certificate

/- Command line text adapter. The correctness theorems concern the typed
   inputs of fit and certified. Parsing and rendering live outside them. -/
open Fit Fit.Rational

namespace Runner

abbrev E := Except String
def nat (t : String) : E ℕ :=
  match t.toNat? with
  | some n => .ok n
  | none => .error ("invalid natural " ++ t)

def index (n : ℕ) (t : String) : E (Fin n) := do
  let i ← nat t
  if h : i < n then return ⟨i,h⟩
  else throw ("index out of range " ++ t)

def rat (s : String) : E ℚ := do
  match s.splitOn "/" with
  | [a] =>
    let some i := a.toInt? | throw ("invalid integer " ++ s)
    return i
  | [a,b] =>
    let some i := a.toInt? | throw ("invalid numerator " ++ a)
    let j ← nat b
    if j == 0 then throw "zero denominator"
    return (i:ℚ) / (j:ℚ)
  | _ => throw ("invalid fraction " ++ s)

def tokens (body : String) : List (List String) :=
  ((body.splitOn "\n").map fun line =>
    (((line.splitOn "#").headD "").splitToList Char.isWhitespace).filter (!·.isEmpty)).filter (!·.isEmpty)

def display {n : ℕ} (D U : Data (Fin n)) : String :=
  let M := (List.finRange n).map fun i =>
    String.intercalate "  " ((List.finRange n).map fun j => toString (U (i,j)))
  let err := ∑ e ∈ edges (Fin n), (U e - D e)^2
  String.intercalate "\n" (["n = " ++ toString n, "SSE = " ++ toString err] ++ M)

def run (mode : String) (body : String) : E String := do
  let [t] :: lines := tokens body | throw "expected n on the first line"
  let n ← nat t
  let idx := index n
  let mut data : List ((Fin n × Fin n) × ℚ) := []
  let mut weights : List ((Fin n × Fin n) × ℚ × ℚ) := []
  let mut lower : List ((Fin n × Fin n) × ℚ) := []
  let mut prices : List (Price (Fin n)) := []
  for line in lines do
    match line with
    | ["d",a,b,t] =>
      let i ← idx a
      let j ← idx b
      if i ≥ j then throw "d needs i < j"
      if data.any (fun x => x.1 == (i,j)) then throw "duplicate d"
      data := ((i,j),← rat t) :: data
    | ["p",a,b,s,t] =>
      if mode != "check" then throw "p requires check mode"
      let i ← idx a
      let j ← idx b
      if i ≥ j then throw "p needs i < j"
      let h ← rat s
      if weights.any (fun x => x.1 == (i,j) && x.2.1 == h) then throw "duplicate p"
      weights := ((i,j),h,← rat t) :: weights
    | ["b",a,b,t] =>
      if mode != "check" then throw "b requires check mode"
      let e := (← idx a, ← idx b)
      if lower.any (fun x => x.1 == e) then throw "duplicate b"
      lower := (e,← rat t) :: lower
    | ["w",a,b,c,s,t] =>
      if mode != "check" then throw "w requires check mode"
      prices := ⟨← idx a,← idx b,← idx c,← rat s,← rat t⟩ :: prices
    | _ => throw ("unrecognized line " ++ String.intercalate " " line)
  if data.length != (edges (Fin n)).card then throw "missing input edges"
  let D : Data (Fin n) := fun e => (data.lookup e).getD 0
  let L := grid D
  if mode == "solve" then return display D (fit D)
  if mode == "grid" then return String.intercalate " " (L.sort.map toString)
  if mode != "check" then throw "expected solve, grid or check"
  for w in weights do
    if w.2.1 ∉ L then throw "p height is outside the input grid"
  let lo := floorH D
  let p : Plan (Fin n) := fun (i,j) h =>
    if i = j then (if h = lo then 1 else 0)
    else ((weights.find? fun x => x.1 == (min i j,max i j) && x.2.1 == h).map Prod.snd).map
      Prod.snd |>.getD 0
  let b : Data (Fin n) := fun e => (lower.lookup e).getD 0
  let some U := certified D p prices b | throw "certificate rejected"
  return "certificate accepted\n" ++ display D U

end Runner

public def main (args : List String) : IO UInt32 := do
  let [mode,path] := args | do
    IO.eprintln "usage: lake env lean --run Cli.lean solve|grid|check FILE"
    return 2
  match Runner.run mode (← IO.FS.readFile path) with
  | .ok s => IO.println s; return 0
  | .error msg => IO.eprintln msg; return 1
