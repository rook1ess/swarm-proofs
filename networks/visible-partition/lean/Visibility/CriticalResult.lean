module
public import Visibility.CriticalGraph

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Critical

theorem bounded_overlap (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    model.replicaOverlap 4 sign n ≤ ε + replicas (model.iid n) (model.channel 4) (bad ε) := by
  have h (x y : Bits n) : overlap sign x y ≤ ε + bad ε x y := by
    change |R x y| ≤ ε + hit (fun z => ε < |R x z|) y
    unfold hit
    split
    · linarith [R_le x y]
    · rename_i he
      simpa using not_lt.mp he
  have he := expect_mono ((model.iid n).output (model.channel 4)) fun g =>
    twice_mono ((model.iid n).posterior (model.channel 4) g) h
  unfold SBM.replicaOverlap replicas twice
  simpa only [twice,expect_add,expect_const] using he

/-- Non-reconstruction at exactly (6,2), on the original Bernoulli graph.
The proof does not assume the graph-to-BP limit or any rate for it. -/
theorem invisible : model.Invisible 4 sign := by
  apply (model.invisible_iff _ _).mpr
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(bad_small (half_pos hε)).eventually_lt_const (half_pos hε)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (model.replica_nonneg _ _ _)]
  exact (bounded_overlap _ (half_pos hε) n).trans_lt (by linarith)

theorem all_centered {f : Bool → ℝ} (hf : model.prior.expect f = 0) :
    model.Invisible 4 f := by
  have he : ∀ a, f a = f true * sign a := by
    rw [expect,Fintype.sum_bool,half,half] at hf
    intro a
    cases a <;> simp [sign]
    linarith
  intro x
  have eq (n : ℕ) : model.gain 4 f (x n) = |f true| * model.gain 4 sign (x n) := by
    rw [SBM.gain,SBM.gain,← expect_mul_left]
    apply expect_congr
    intro z
    have hw : signedSum f (x n) z = f true * signedSum sign (x n) z := by
      rw [signedSum,signedSum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he (z.1 i)]
      ring
    rw [correlation,correlation,hw,mul_div_assoc,abs_mul]
  simp only [eq]
  simpa only [mul_zero] using (invisible x).const_mul |f true|

theorem no_positive_at_or_below {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 4)
    {f : Bool → ℝ} (hf : model.prior.expect f = 0) :
    ¬ model.Mean s f ∧ ¬ model.High s f := by
  have he : ¬ model.Mean s f := fun h =>
    SBM.Invisible.not_mean _ _ _ (all_centered hf)
      (model.mean_mono hs (by norm_num) hs' h)
  exact ⟨he,fun h => he (SBM.High.mean _ _ _ h)⟩

end Critical
end Visibility
