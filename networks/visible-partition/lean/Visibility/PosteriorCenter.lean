module
public import Visibility.ResidualLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Visibility.Star MeasureTheory
variable {L : Type*} [Fintype L] [DecidableEq L] {n m : ℕ} [NeZero n] (M : SBM L)

def centerErr (a : L) (μ : Law L) := |(∫ u, u.val a ∂μ.toMeasure) - M.prior.weight a|

theorem center_error (a : L) (Q : FiniteLaw (Labels n L)) :
    M.centerErr a (emp Q) ≤
      Q.expect (fun x => |empiricalMean (indic id a) x - M.prior.weight a|) := by
  rw [centerErr,emp,empirical_eval _ _ _ (coord_cont a)]
  have he : (uniform (Fin n)).expect (fun i => (message Q (labelsAt n i)).val a) =
      Q.expect (fun x => empiricalMean (indic id a) x) := by
    rw [show (fun i => (message Q (labelsAt n i)).val a) =
        (fun i => Q.expect (indic (labelsAt n i) a)) from rfl,swap_expect]
    rfl
  rw [he]
  have h := abs_expect_sum Q (fun x => empiricalMean (indic id a) x - M.prior.weight a)
  rwa [expect_sub,expect_const] at h

theorem center_bound (a : L) (t : ℝ) (hm : 0 < m) :
    M.sampleEval t m n (M.centerErr a) ≤ 2 / Real.sqrt n := by
  rw [sample_eval]
  apply (sample_mono (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel t) m
    (G := fun Q => Q.expect fun x => |empiricalMean (indic id a) x - M.prior.weight a|)
    (fun Q => M.center_error a Q)).trans
  rw [sample_tower _ _ _ _ hm]
  have h := iid_fluctuation (n := n) M.prior (indic id a) zero_le_one
    (fun i => by simp [indic]; split <;> simp)
  have he : M.prior.expect (indic id a) = M.prior.weight a := by simp [expect,indic]
  rw [he,mul_one] at h
  exact h

abbrev Checks (L : Type*) [Fintype L] := L ⊕ C(Msg L,ℝ)

def deviation (t : ℝ) : Checks L → Law L → ℝ
  | .inl a => M.centerErr a
  | .inr f => fun μ => (M.residual t f μ)^2

omit [DecidableEq L] in
theorem deviation_cont {t : ℝ} (ht : 0 < t) (i : Checks L) : Continuous (M.deviation t i) := by
  cases i with
  | inl a => exact ((law_cont (coord_cont a)).sub continuous_const).abs
  | inr f => exact (M.residual_cont ht.le f).pow 2

omit [DecidableEq L] in
theorem deviation_pos (t : ℝ) (i : Checks L) (μ : Law L) : 0 ≤ M.deviation t i μ := by
  cases i
  · exact abs_nonneg _
  · exact sq_nonneg _

omit [DecidableEq L] in
theorem deviation_zero {t : ℝ} (ht : 0 < t) (μ : Law L)
    (h : ∀ i, M.deviation t i μ = 0) : M.Fixed t μ := by
  have hp : M.HasPrior μ := fun a => sub_eq_zero.mp (abs_eq_zero.mp (h (.inl a)))
  refine ⟨hp,?_⟩
  have he : μ = M.updateLaw ht.le hp := by
    apply ext_law
    intro f
    have hf : M.residual t f μ = 0 := sq_eq_zero_iff.mp (h (.inr f))
    exact (sub_eq_zero.mp hf).trans (M.bpValue_eq ht.le hp f)
  exact congrArg ProbabilityMeasure.toMeasure he.symm

theorem deviation_limit {t ε : ℝ} (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (i : Checks L) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, M.sampleEval (s n) m n (M.deviation t i) ≤ ε := by
  cases i with
  | inl a =>
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    filter_upwards [eventually_gt_atTop (0:ℕ),(step_zero 2).eventually_lt_const hε] with n hn he
    have : NeZero n := ⟨hn.ne'⟩
    exact (M.center_bound a (s n) hm).trans he.le
  | inr f => exact M.residual_limit ht hs f hε

end SBM
end Visibility
