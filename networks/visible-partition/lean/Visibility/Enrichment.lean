module
public import Visibility.Superpose
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real

/-- Each of the terms is continuous, and its absolute value is bounded by
a summable constant independent of the base observation. -/
theorem integral_series {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {p : Measure X} [IsProbabilityMeasure p]
    {F : ℕ → X → ℝ} (hc : ∀ j, Continuous (F j)) {a : ℕ → ℝ}
    (ha : Summable a) (hb : ∀ j v, ‖F j v‖ ≤ a j) :
    (∫ v, ∑' j, F j v ∂p) = ∑' j, ∫ v, F j v ∂p := by
  symm
  apply integral_tsum_of_summable_integral_norm (fun i => compact_int (hc i))
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
    (fun j => ?_) ha
  exact (integral_mono (compact_int (hc j).norm) (integrable_const (a j))
    (hb j)).trans_eq (by simp)

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L)
    {s h b : ℝ} {μ : Law L} {k j : ℕ}

theorem star_append (s h : ℝ) (v : Children L k) (w : Children L j) (a : L) :
    M.star (s+h) a (Fin.append v w) =
      M.star s a v * exp (-h*(M.degree a-1)) * ∏ i, M.field a (w i) := by
  simp only [star, Fin.prod_univ_add, Fin.append_left, Fin.append_right, neg_add,
    add_mul,exp_add]
  ring

theorem appended_moment (hm : M.HasPrior μ) (s h : ℝ) (v : Children L k) (c : L → ℝ) :
    Moment μ h (fun _ w => M.test (s+h) (linearTest c) (Fin.append v w))
      (M.test s (linearTest c) v) := by
  have he (a : L) : Moment μ h (fun _ w => c a * M.star (s+h) a (Fin.append v w))
      (c a * M.star s a v) := by
    have hh := (Moment.product μ h (M.field_cont a)).scale
      (M.star s a v * exp (-h*(M.degree a-1)))
    rw [M.field_mean hm,mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one] at hh
    simpa only [M.star_append,neg_mul] using hh.scale (c a)
  have eq {n : ℕ} (u : Children L n) (t : ℝ) :
      M.test t (linearTest c) u = ∑ a, c a * M.star t a u := by
    rw [test,linearTest,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_left_comm,M.root_weight]
  simp only [eq]
  exact Moment.total he

theorem test_envelope (ht : 0 ≤ s) (hb : ∀ a c, M.kernel a c ≤ b)
    (f : C(Msg L,ℝ)) (v : Children L k) :
    ‖M.test s f v‖ ≤ exp s * b^k * ‖f‖ := by
  rw [test,norm_mul,Real.norm_of_nonneg (M.mass_pos _ _).le]
  exact mul_le_mul (M.mass_upper hb ht v) (f.norm_coe_le_norm _) (norm_nonneg _)
    ((M.mass_pos _ _).le.trans (M.mass_upper hb ht v))

def added (μ : Law L) (s h : ℝ) (f : C(Msg L,ℝ)) (j : ℕ) (v : Children L k) :=
  pois h j * ∫ w, M.test (s+h) f (Fin.append v w) ∂draws μ j

theorem added_cont (μ : Law L) (s h : ℝ) (f : C(Msg L,ℝ)) (j : ℕ) :
    Continuous (M.added (k := k) μ s h f j) := by
  have hc : Continuous (Function.uncurry
      (fun (v : Children L k) (w : Children L j) => M.test (s+h) f (Fin.append v w))) :=
    (M.test_cont _ f.continuous).comp append_cont
  have hh := continuous_parametric_integral_of_continuous (μ := draws μ j) hc isCompact_univ
  simp only [Measure.restrict_univ] at hh
  exact continuous_const.mul hh

theorem added_bound (μ : Law L) (hs : 0 ≤ s) (hh : 0 ≤ h) (hb : ∀ a c, M.kernel a c ≤ b)
    (f : C(Msg L,ℝ)) (j : ℕ) (v : Children L k) :
    ‖M.added μ s h f j v‖ ≤ pois h j * b^j * (exp (s+h) * b^k * ‖f‖) := by
  rw [added,norm_mul,Real.norm_of_nonneg (pois_nonneg hh j)]
  have he (w : Children L j) := M.test_envelope (add_nonneg hs hh) hb f (Fin.append v w)
  have hu := norm_integral_le_of_norm_le_const (μ := draws μ j)
    (f := fun w => M.test (s+h) f (Fin.append v w)) (Eventually.of_forall he)
  rw [probReal_univ,mul_one] at hu
  apply (mul_le_mul_of_nonneg_left hu (pois_nonneg hh j)).trans_eq
  rw [pow_add]; ring

theorem added_lower (hm : M.HasPrior μ) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (f : C(Msg L,ℝ)) (hf : Supported f) (v : Children L k) :
    M.test s f v ≤ ∑' j, M.added μ s h f j v := by
  obtain ⟨c,he,hc⟩ := hf.2 (M.root s v)
  obtain ⟨b,_,hb⟩ := M.bound
  have hsum : Summable fun j => M.added μ s h f j v :=
    Summable.of_norm_bounded ((pois_geom h b).mul_right _)
      (fun j => M.added_bound μ hs hh hb f j v)
  have hi := M.appended_moment hm s h v c
  have hz : M.test s f v = M.test s (linearTest c) v := by rw [test,test,he]
  rw [hz,← hi.sum.tsum_eq]
  apply hi.sum.summable.tsum_le_tsum _ hsum
  intro j
  apply mul_le_mul_of_nonneg_left _ (pois_nonneg hh j)
  have hw : Continuous (fun w : Children L j => Fin.append v w) :=
    append_cont.comp (continuous_const.prodMk continuous_id)
  apply integral_mono (compact_int (hi.cont j))
    (compact_int ((M.test_cont _ f.continuous).comp hw))
  intro w
  exact mul_le_mul_of_nonneg_left (hc _) (M.mass_pos _ _).le

end SBM
end Visibility
