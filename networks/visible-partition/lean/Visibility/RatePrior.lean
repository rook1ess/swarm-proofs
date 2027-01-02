module
public import Visibility.RateContract
public import Visibility.SampleSquare

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The hidden part averaged over all vertices has mean square of order one over n. -/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}
  {n : ℕ} [NeZero n]

theorem prior_square (M : SBM L) {f : L → ℝ} {B : ℝ} (hb : ∀ a, |f a| ≤ B)
    (h₀ : M.prior.expect f = 0) :
    (M.iid n).expect (fun x => empiricalMean f x^2) ≤ (2*B)^2/n := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let F := fun _ : Fin n => f
  let P := fun _ : Fin n => M.prior
  have hv := Listing.total_variance P F fun _ i => hb i
  rw [covariance_centered,Listing.total_mean] at hv
  simp only [F,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← sq,P,h₀,
    mul_zero,sub_zero] at hv
  have he (x : Labels n L) : empiricalMean f x^2 = (Listing.totalValue F x^2)/(n:ℝ)^2 := by
    rw [empiricalMean,expect_uniform,Fintype.card_fin,Listing.totalValue]
    unfold F
    rw [div_pow]
  simp only [he,expect_div]
  exact (div_le_div_of_nonneg_right hv (sq_nonneg (n:ℝ))).trans_eq (by field_simp)

variable [DecidableEq L]

/-- The hidden part of a coordinate, as a function of the label. -/
def hideTest (M : SBM L) (π : Grouping L C) (c l : L) : ℝ :=
  (if l = c then 1 else 0)-M.prior.weight c/(M.coarsePrior π).weight (π.val c)*
    (if π.val l = π.val c then 1 else 0)

theorem hide_linear (c : L) (u : Msg L) :
    hide M π u.val c = linearTest (hideTest M π c) u := by
  have h₁ : ∑ l, (if l = c then (1:ℝ) else 0)*u.val l = u.val c := by simp
  have h₂ : ∑ l, (if π.val l = π.val c then (1:ℝ) else 0)*u.val l =
      ∑ l, if π.val l = π.val c then u.val l else 0 :=
    Finset.sum_congr rfl fun l _ => by split <;> simp
  unfold hide linearTest hideTest
  simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,h₁,h₂]
  ring

theorem hideTest_mean (c : L) : M.prior.expect (hideTest M π c) = 0 := by
  have h₁ : M.prior.expect (fun l => if l = c then (1:ℝ) else 0) = M.prior.weight c := by
    simp [expect]
  have h₂ : M.prior.expect (fun l => if π.val l = π.val c then (1:ℝ) else 0) =
      (M.coarsePrior π).weight (π.val c) := by
    change ∑ l, M.prior.weight l*_ = ∑ l, M.part π (π.val c) l
    exact Finset.sum_congr rfl fun l _ => by
      unfold part
      split <;> simp
  unfold hideTest
  rw [expect_sub,expect_mul_left,h₁,h₂,div_mul_cancel₀ _ (M.coarse_pos π _).ne',sub_self]

theorem hideTest_abs (c l : L) : |hideTest M π c l| ≤ 1 := by
  have hP := M.coarse_pos π (π.val c)
  have h₁ : M.prior.weight c ≤ (M.coarsePrior π).weight (π.val c) := by
    have h := Finset.single_le_sum (f := M.part π (π.val c)) (fun a _ => M.part_nonneg π _ a)
      (Finset.mem_univ c)
    have he : M.part π (π.val c) c = M.prior.weight c := by simp [part]
    rw [he] at h
    exact h
  have h₂ : 0 ≤ M.prior.weight c/(M.coarsePrior π).weight (π.val c) := by
    have := M.prior.nonneg c
    positivity
  have h₃ : M.prior.weight c/(M.coarsePrior π).weight (π.val c) ≤ 1 := (div_le_one hP).mpr h₁
  unfold hideTest
  by_cases h : l = c
  · subst h
    simp only [ite_true,mul_one]
    rw [abs_le]
    constructor <;> linarith
  · simp only [h,ite_false,zero_sub,abs_neg]
    split
    · rw [mul_one,abs_of_nonneg h₂]
      exact h₃
    · simp

/-- The mean over the vertices as a posterior mean. -/
theorem hide_posterior (P : FiniteLaw (Labels n L)) (c : L) :
    ∫ u, hide M π u.val c ∂(emp P).toMeasure =
      P.expect fun x => empiricalMean (hideTest M π c) x := by
  rw [emp_mean P (hide_cont c)]
  unfold empiricalMean
  rw [swap_expect]
  refine expect_congr _ fun i => ?_
  rw [hide_linear]
  exact msg_sum P (labelsAt n i) (hideTest M π c)

/-- The mean square of the average hidden part. -/
theorem hide_average {Y : Type v} [Fintype Y] (V : Side L Y) (t : ℝ) (c : L) :
    V.fullEval M (n := n) t (fun P => (∫ u, hide M π u.val c ∂(emp P).toMeasure)^2) ≤ 4/n := by
  have h₁ := V.full_mono M (n := n) t
    (F := fun P => (∫ u, hide M π u.val c ∂(emp P).toMeasure)^2)
    (G := fun P => P.expect fun x => empiricalMean (hideTest M π c) x^2) fun P => by
      change (∫ u, hide M π u.val c ∂(emp P).toMeasure)^2 ≤ _
      rw [hide_posterior]
      exact sq_expect_le_expect_sq _ _
  apply h₁.trans
  have h₂ : V.fullEval M (n := n) t
      (fun P => P.expect fun x => empiricalMean (hideTest M π c) x^2) =
      (M.iid n).expect fun x => empiricalMean (hideTest M π c) x^2 := by
    unfold Side.fullEval condition
    simp only [replica_marginal]
  rw [h₂]
  exact (prior_square M (hideTest_abs c) (hideTest_mean c)).trans_eq (by norm_num)

end Inside
end Visibility
