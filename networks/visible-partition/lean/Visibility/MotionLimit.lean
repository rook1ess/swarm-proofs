module
public import Visibility.VertexUpper

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


def motionFunction (b d ρ s e u D : ℝ) :=
  let q := (Fintype.card L:ℝ)
  let k := diagonalCost M s b
  let B := (16*(ρ*exp (-(s*b)))*exp s * D + 109*q^2*(4*k*e))/(ρ*exp (-(s*b)))^2
  let A := k*e+M.scaleSum s*q^2*B
  u+√((q^2*coordScale s b d ρ)*A)

omit [DecidableEq L] in
theorem motion_eq (n : ℕ) (D : ℝ) :
    motionCost M t b d ρ n D = motionFunction M b d ρ t (1/n) (2/((n:ℝ)+1)) D := by
  unfold motionCost motionFunction
  dsimp only
  unfold cavityCap burdenCap
  simp only [mul_one,div_eq_mul_inv,← mul_assoc]

omit [DecidableEq L] in
theorem motion_cont (b d : ℝ) (hp : 0 < ρ) :
    Continuous (fun x : ℝ × ℝ × ℝ × ℝ => motionFunction M b d ρ x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have h (u : ℝ) : (ρ*exp (-(u*b)))^2 ≠ 0 := by positivity
  have h' (u : ℝ) : ρ*exp (-(u*b)) ≠ 0 := by positivity
  unfold motionFunction
  dsimp only
  unfold coordScale diagonalCost listScale scaleSum
  fun_prop (disch := first | exact h _ | exact h' _ | (intro x; positivity) | positivity)

variable {X : Type*} {l : Filter X} {m : X → ℕ} {T D E : X → ℝ}

omit [DecidableEq L] in
theorem motion_limit (b d : ℝ) (hp : 0 < ρ) (hn : Tendsto m l atTop)
    (ht : Tendsto T l (𝓝 t)) (hD : Tendsto D l (𝓝 0)) :
    Tendsto (fun i => motionCost M (T i) b d ρ (m i) (D i)) l (𝓝 0) := by
  have hu : Tendsto (fun i => (m i:ℝ)+1) l atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp ((tendsto_add_atTop_nat 1).comp hn)
  have he := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn).const_div_atTop (1:ℝ)
  have hh := (motion_cont M b d hp).continuousAt.tendsto.comp
    (ht.prodMk_nhds (he.prodMk_nhds ((hu.const_div_atTop 2).prodMk_nhds hD)))
  have hz : motionFunction M b d ρ t 0 0 0 = 0 := by simp [motionFunction]
  simpa only [Function.comp_def,hz,motion_eq] using hh

omit [DecidableEq L] in
theorem vertex_error_limit (b d c C A B : ℝ) (hp : 0 < ρ) (hn : Tendsto m l atTop)
    (ht : Tendsto T l (𝓝 t)) (hD : Tendsto D l (𝓝 0)) (hE : Tendsto E l (𝓝 0)) :
    Tendsto (fun i => vertexError M (m i) (T i) b d ρ c C A B (D i) (E i)) l (𝓝 0) := by
  have hs := old_limit hn ht
  have he := (((((hs.sub ht).abs).add hE).const_mul B).add
    ((motion_limit M b d hp hn hs hD).const_mul A)).add (adjacent_limit M b d c C hp hn ht hD)
  simpa only [vertexError,sub_self,abs_zero,add_zero,mul_zero] using he

omit [DecidableEq L] in
theorem vertex_error_cont (n : ℕ) (t b d c C A B : ℝ) :
    Continuous (fun p : ℝ × ℝ => vertexError M n t b d ρ c C A B p.1 p.2) := by
  simp only [vertexError,motion_eq,adjacent_eq,motionFunction,adjacentFunction]
  fun_prop

end Side
end Visibility
