module
public import Visibility.PosteriorCenter

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {t ε : ℝ}

theorem sample_mono_law {f g : Law L → ℝ} (h : ∀ μ, f μ ≤ g μ) (s : ℝ) (m n : ℕ) :
    M.sampleEval s m n f ≤ M.sampleEval s m n g := by
  unfold sampleEval
  split
  · exact expect_mono _ fun _ => pins_mono _ _ _ _ fun Q => h _
  · exact le_rfl

theorem average_penalty {I : Type*} (s : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (g : I → Law L → ℝ) (S : Finset I) (C B : ℝ) :
    M.sampleEval s m n (fun μ => B + C * ∑ i ∈ S, g i μ) =
      B + C * ∑ i ∈ S, M.sampleEval s m n (g i) := by
  have : NeZero n := ⟨hn.ne'⟩
  simp only [M.sample_eval (n := n),Pin.sample_add,Pin.sample_mul,Pin.sample_const _ _ _ _ hm,
    Pin.sample_sum _ _ _ _ _ hm]

/-- All limit points are supported on BP fixed laws. This result alone
makes no claim about their position within the ordered set of fixed laws. -/
theorem fixed_concentration (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    {f : Law L → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ μ, M.Fixed t μ → f μ ≤ B)
    (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, M.sampleEval (s n) m n f ≤ B + ε := by
  obtain ⟨S,C,hC,h⟩ := compact_tests (f := fun μ => f μ - B) (g := M.deviation t)
    (hf.sub continuous_const) (M.deviation_cont ht) (M.deviation_pos t)
    (fun μ h => sub_nonpos.mpr (hB μ (M.deviation_zero ht μ h))) (half_pos hε)
  let δ := ε/2/(C*(S.card+1))
  have hd : 0 < δ := by unfold δ; positivity
  have ha : ∀ᶠ m : ℕ in atTop, ∀ i ∈ S, ∀ᶠ n : ℕ in atTop,
      M.sampleEval (s n) m n (M.deviation t i) ≤ δ :=
    S.eventually_all.mpr fun i _ => M.deviation_limit ht hs i hd
  filter_upwards [eventually_gt_atTop (0:ℕ),ha] with m hm hh
  filter_upwards [eventually_gt_atTop (0:ℕ), S.eventually_all.mpr hh] with n hn he
  have hb : ∀ μ, f μ ≤ (B+ε/2) + C * ∑ i ∈ S, M.deviation t i μ := fun μ => by linarith [h μ]
  apply (M.sample_mono_law (g := fun μ => (B+ε/2) + C * ∑ i ∈ S, M.deviation t i μ)
    hb (s n) m n).trans
  rw [M.average_penalty _ hm hn (M.deviation t)]
  have hl := Finset.sum_le_card_nsmul S _ _ he
  rw [nsmul_eq_mul] at hl
  have heq : δ * (C*(S.card+1)) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hl hC.le,mul_pos hC hd]

theorem potential_upper (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      M.sampleEval (s n) m n (M.potential (s n)) ≤ M.F t + ε := by
  have hu := uniform_density (F := M.potential) ht M.all_value_cont hs (half_pos hε)
  filter_upwards [eventually_gt_atTop (0:ℕ),M.fixed_concentration ht hs (M.potential_cont ht.le)
    (fun _ => M.fixed_le ht.le) (half_pos hε)] with m hm hh
  filter_upwards [eventually_gt_atTop (0:ℕ),hu,hh] with n hn ha hb
  have hx := M.sample_mono_law (f := fun μ => M.potential (s n) μ - M.potential t μ)
    (g := fun _ => ε/2) (fun μ => (abs_le.mp (ha μ)).2) (s n) m n
  rw [sample_sub,sample_const _ _ hm hn] at hx
  linarith

end SBM
end Visibility
