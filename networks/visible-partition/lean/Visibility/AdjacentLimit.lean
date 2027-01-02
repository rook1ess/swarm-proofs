module
public import Visibility.AdjustedIncrement

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


variable {c C : ℝ}

def adjacentFunction (b d ρ c C t s e D : ℝ) :=
  let q := (Fintype.card L:ℝ)
  let k := diagonalCost M s b
  let B := (16*(ρ*exp (-(s*b)))*exp s * D + 109*q^2*(4*k*e))/(ρ*exp (-(s*b)))^2
  let A := k*e+M.scaleSum s*q^2*B
  let J := 2*(2*exp (s*b))^2*(4*q*A)+2*(exp s*((2*s^2+s)*e))^2
  let R := t*e*GraphKL.edgeCost d b +
    ((2*b+1)^2/2*e+GraphKL.width d b*b/2*(q*√B))
  √(exp (-s)*exp (s*(4*(b*c)^2))*J) +
    √(infoCap (Fintype.card L) s b C*A) + s*R

omit [DecidableEq L] in
theorem adjacent_eq (n : ℕ) (D : ℝ) :
    adjacentCost M n t b d ρ c C D =
      adjacentFunction M b d ρ c C t (oldDensity n t) (1/n) D := by
  unfold adjacentCost adjacentFunction
  dsimp only
  unfold incrementCost logCap logRisk tangentCost cavityCap burdenCap
  simp only [mul_one,div_eq_mul_inv,mul_inv_rev,← mul_assoc,mul_comm (↑n:ℝ)⁻¹ (2:ℝ)⁻¹]

omit [DecidableEq L] in
theorem adjacent_zero (b d ρ c C t s : ℝ) : adjacentFunction M b d ρ c C t s 0 0 = 0 := by
  simp [adjacentFunction]

omit [DecidableEq L] in
theorem adjacent_cont (b d c C : ℝ) (hp : 0 < ρ) :
    Continuous (fun x : ℝ × ℝ × ℝ × ℝ => adjacentFunction M b d ρ c C x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have h (u : ℝ) : (ρ*exp (-(u*b)))^2 ≠ 0 := by positivity
  unfold adjacentFunction
  dsimp only
  unfold infoCap diagonalCost listScale scaleSum
  fun_prop (disch := first | exact h _ | (intro x; positivity) | positivity)

variable {X : Type*} {l : Filter X} {m : X → ℕ} {T D : X → ℝ}

theorem old_limit (hn : Tendsto m l atTop) (ht : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => oldDensity (m i) (T i)) l (𝓝 t) := by
  have hu : Tendsto (fun i => (m i:ℝ)+1) l atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp ((tendsto_add_atTop_nat 1).comp hn)
  have he := ht.sub (ht.div_atTop hu)
  rw [sub_zero] at he
  exact he.congr fun i => by rw [← old_gap,sub_sub_cancel]

omit [DecidableEq L] in
theorem adjacent_limit (b d c C : ℝ) (hp : 0 < ρ) (hn : Tendsto m l atTop)
    (ht : Tendsto T l (𝓝 t)) (hD : Tendsto D l (𝓝 0)) :
    Tendsto (fun i => adjacentCost M (m i) (T i) b d ρ c C (D i)) l (𝓝 0) := by
  have he := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn).const_div_atTop (1:ℝ)
  have hs := old_limit hn ht
  have hh := (adjacent_cont M b d c C hp).continuousAt.tendsto.comp
    (ht.prodMk_nhds (hs.prodMk_nhds (he.prodMk_nhds hD)))
  simpa only [Function.comp_def,adjacent_zero,adjacent_eq] using hh

end Side
end Visibility
