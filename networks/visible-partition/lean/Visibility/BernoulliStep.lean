module
public import Visibility.PoissonStep
public import Astra.Concentration
public import Astra.Graph

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Real Function
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℝ} {f : ℕ → ℝ} {C u : ℝ}

def advance (u : ℝ) (f : ℕ → ℝ) (k : ℕ) := u*f (k+1)+(1-u)*f k

theorem Growth.advance_bound (hf : Growth f C) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Growth (advance u f) (C*exp u) := by
  intro k
  unfold advance
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_nonneg (sub_nonneg.mpr hu.2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hf (k+1)) hu.1)
    (mul_le_mul_of_nonneg_left (hf k) (sub_nonneg.mpr hu.2))).trans
  rw [pow_succ]
  have hc := hf.nonneg
  linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp u) (show 0 ≤ C*2^k by positivity)]

theorem Growth.advance_eq (hf : Growth f C) (hu : u ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    poissonAverage (advance u f) t = poissonAverage f t + u * poissonAverage (step f) t := by
  apply ((hf.advance_bound hu).has_sum t).unique
  convert (hf.has_sum t).add ((hf.difference.has_sum t).mul_left u) using 1
  funext k
  simp only [advance,step]
  ring

def tally (s : Finset I) (x : I → Bool) := ∑ i ∈ s, if x i then 1 else (0:ℕ)
def coins (p : I → ℝ) := FiniteLaw.pi fun i => coin (p i)

omit [Fintype I] in
theorem tally_out {i : I} {s : Finset I} (hi : i ∉ s) (x : I → Bool) (b : Bool) :
    tally s (update x i b) = tally s x := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

theorem tally_insert {i : I} {s : Finset I} (hi : i ∉ s) (hp : p i ∈ Set.Icc (0:ℝ) 1)
    (f : ℕ → ℝ) :
    (coins p).expect (fun x => f (tally (insert i s) x)) =
      (coins p).expect (fun x => advance (p i) f (tally s x)) := by
  rw [coins,← average_invariant (fun j => coin (p j)) i]
  apply expect_congr
  intro x
  rw [average,coin_mean hp]
  have h (b : Bool) : tally (insert i s) (update x i b) =
      (if b then 1 else 0) + tally s x := by
    rw [← tally_out hi x b,tally,Finset.sum_insert hi,update_self]
    rfl
  simp [h,advance,add_comm]

end DegreeTest
end Visibility
