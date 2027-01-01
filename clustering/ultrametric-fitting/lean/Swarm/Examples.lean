module
public import Swarm.Certificate
meta import Swarm.Certificate

open Fit Fit.Rational

meta def matrixOut {n : ℕ} (u : Data (Fin n)) :=
  (List.finRange n).map fun i => (List.finRange n).map fun j => u (i,j)

#eval matrixOut (fit (fun _ : Fin 0 × Fin 0 => 0))
#eval matrixOut (fit (fun _ : Fin 1 × Fin 1 => 7))
#eval matrixOut (fit (fun _ : Fin 2 × Fin 2 => -5))
#eval matrixOut (fit (fun _ : Fin 2 × Fin 2 => 7/3))

meta def triangle : Data (Fin 3) := fun e =>
  if e = (0,1) then 1 else if e = (0,2) then 2 else 3

meta def law3 : Plan (Fin 3) := fun (i,j) h =>
  if i = j ∨ (i ≠ 2 ∧ j ≠ 2) then (if h = 1 then 1 else 0)
  else if h = 2 then 1/20 else if h = 3 then 19/20 else 0

#eval (grid triangle).card
#eval matrixOut (roundPlan triangle law3)

/- Exact certificate for the non-ultrametric triangle (1,2,3). -/
meta def best3 : Plan (Fin 3) := fun (i,j) h =>
  if h = (if i = j ∨ (i ≠ 2 ∧ j ≠ 2) then 1 else 5/2) then 1 else 0

meta def prices3 : List (Price (Fin 3)) :=
  (List.range 20).flatMap fun k =>
    [⟨1,2,0,2+(k:ℚ)/20,1/20⟩, ⟨2,1,0,2+(k:ℚ)/20,1/20⟩]

meta def lower3 : Data (Fin 3) := fun (i,j) =>
  if i = j ∨ (i ≠ 2 ∧ j ≠ 2) then 0 else if i = 0 ∨ j = 0 then -1/4 else 3/4

#eval qcost (padded triangle) (grid triangle) best3
#eval (certified triangle best3 prices3 lower3).map matrixOut
#eval check triangle best3 [] lower3
#eval check triangle law3 prices3 lower3

