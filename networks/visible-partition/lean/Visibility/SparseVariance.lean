module
public import Visibility.OneSidedVariance
public import Astra.Graph

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Function NoiseFloor
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℝ} {B : ℝ}

def swing (f : (I → Bool) → ℝ) (i : I) (x : I → Bool) :=
  (f (update x i true)-f (update x i false))^2

omit [Fintype I] in
theorem pair_loss (f : (I → Bool) → ℝ) (i : I) (x : I → Bool) {u : ℝ}
    (h : u ∈ Set.Icc (0:ℝ) 1) :
    (coin u).expect (fun a => (coin u).expect (plus f i (update x i a))) =
      u*(1-u)*swing f i x := by
  rw [coin_mean h,coin_mean h,coin_mean h]
  have he := plus_split f i (update x i false) true
  simp only [update_self,update_idem] at he
  rw [swing,he]
  simp only [plus,jump,update_idem,sub_self,max_self]
  ring

theorem inc_bound (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (f : (I → Bool) → ℝ) (i : I)
    (h : (FiniteLaw.pi fun i => coin (p i)).expect (swing f i) ≤ B) :
    inc (fun i => coin (p i)) f i ≤ p i * B := by
  let P := FiniteLaw.pi fun i => coin (p i)
  have he : inc (fun i => coin (p i)) f i = p i * (1-p i) * P.expect (swing f i) := by
    rw [inc,← average_invariant (fun i => coin (p i)) i]
    unfold average
    rw [← expect_mul_left]
    exact expect_congr _ fun x => pair_loss f i x (hp i)
  rw [he]
  have hs : 0 ≤ P.expect (swing f i) := expect_nonneg _ fun _ => sq_nonneg _
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hp i).1 (sub_le_self _ (hp i).1)) hs).trans
      (mul_le_mul_of_nonneg_left h (hp i).1)

theorem coin_variance (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (f : (I → Bool) → ℝ)
    (h : ∀ i, (FiniteLaw.pi fun i => coin (p i)).expect (swing f i) ≤ B) :
    (FiniteLaw.pi fun i => coin (p i)).covariance f f ≤ (∑ i, p i)*(2*B) := by
  apply (NoiseFloor.variance_aux (fun i => coin (p i)) f Finset.univ
    (fun _ _ e => congrArg f (funext fun i => e i (Finset.mem_univ _)))).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by linarith only [inc_bound hp f i (h i)]

end DegreeTest
end Visibility
