module
public import Visibility.PolyhedralOrder

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t ε : ℝ}

abbrev OrderChecks (L : Type*) [Fintype L] := Checks L ⊕ (Planes L ⊕ Planes L)

def violation (t : ℝ) : OrderChecks L → Law L → ℝ
  | .inl i => M.deviation t i
  | .inr (.inl P) => (P.up (P.mean (M.rightLaw t).val)).test
  | .inr (.inr P) => fun μ => -1 * (P.down (P.mean (M.leftLaw t).val)).test μ

theorem violation_cont (ht : 0 < t) (i : OrderChecks L) : Continuous (M.violation t i) := by
  rcases i with i|P|P
  · exact M.deviation_cont ht i
  · exact (P.up _).test_cont
  · exact continuous_const.mul (P.down _).test_cont

theorem violation_nonneg (t : ℝ) (i : OrderChecks L) (μ : Law L) : 0 ≤ M.violation t i μ := by
  rcases i with i|P|P
  · exact M.deviation_pos t i μ
  · exact le_max_right _ _
  · change 0 ≤ -1 * min (P.mean μ - P.mean (M.leftLaw t).val) 0
    rw [neg_one_mul,neg_nonneg]
    exact min_le_right _ _

theorem violation_zero (ht : 0 < t) (μ : Law L) (h : ∀ i, M.violation t i μ = 0) :
    ∃ x ∈ M.between t, x.val = μ := by
  have hf := M.deviation_zero ht μ (fun i => h (.inl i))
  refine ⟨⟨μ,hf.1⟩,⟨hf,?_,?_⟩,rfl⟩
  · apply Planes.refines M.centre
    intro P
    have hh : -1 * min (P.mean μ - P.mean (M.leftLaw t).val) 0 = 0 := h (.inr (.inr P))
    rw [neg_one_mul,neg_eq_zero] at hh
    exact sub_nonneg.mp (hh.ge.trans (min_le_left _ _))
  · apply Planes.refines M.centre
    intro P
    have hh : max (P.mean μ - P.mean (M.rightLaw t).val) 0 = 0 := h (.inr (.inl P))
    exact sub_nonpos.mp ((le_max_left _ _).trans hh.le)

variable [DecidableEq L]

theorem violation_limit (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (i : OrderChecks L) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, M.sampleEval (s n) m n (M.violation t i) ≤ ε := by
  rcases i with i|P|P
  · exact M.deviation_limit ht hs i hε
  · apply (P.up (P.mean (M.rightLaw t).val)).upper_test M ht hs hε
    change max (P.mean (M.rightLaw t).val - P.mean (M.rightLaw t).val) 0 ≤ 0
    simp
  · apply (P.down (P.mean (M.leftLaw t).val)).lower_test M ht hs hε
    change 0 ≤ min (P.mean (M.leftLaw t).val - P.mean (M.leftLaw t).val) 0
    simp

/-- Along every sequence of densities tending to the given positive value,
the empirical posterior concentrates on the canonical interval of BP fixed laws. -/
theorem posterior_support (ht : 0 < t) : M.PosteriorSupport t := by
  intro s hs f hf B hB ε hε
  have hz (μ) (h : ∀ i, M.violation t i μ = 0) : f μ - B ≤ 0 := by
    obtain ⟨x,hx,rfl⟩ := M.violation_zero ht μ h
    exact sub_nonpos.mpr (hB x hx)
  obtain ⟨S,C,hC,h⟩ := compact_tests (f := fun μ => f μ - B) (g := M.violation t)
    (hf.sub continuous_const) (M.violation_cont ht) (M.violation_nonneg t) hz (half_pos hε)
  let δ := ε/2/(C*(S.card+1))
  have hd : 0 < δ := by unfold δ; positivity
  have ha : ∀ᶠ m : ℕ in atTop, ∀ i ∈ S, ∀ᶠ n : ℕ in atTop,
      M.sampleEval (s n) m n (M.violation t i) ≤ δ :=
    S.eventually_all.mpr fun i _ => M.violation_limit ht hs i hd
  filter_upwards [eventually_gt_atTop (0:ℕ),ha] with m hm hh
  filter_upwards [eventually_gt_atTop (0:ℕ), S.eventually_all.mpr hh] with n hn he
  have hb : ∀ μ, f μ ≤ (B+ε/2) + C * ∑ i ∈ S, M.violation t i μ := fun μ => by linarith [h μ]
  apply (M.sample_mono_law (g := fun μ => (B+ε/2) + C * ∑ i ∈ S, M.violation t i μ)
    hb (s n) m n).trans
  rw [M.average_penalty _ hm hn (M.violation t)]
  have hl := Finset.sum_le_card_nsmul S _ _ he
  rw [nsmul_eq_mul] at hl
  have heq : δ * (C*(S.card+1)) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hl hC.le,mul_pos hC hd]

end SBM
end Visibility
