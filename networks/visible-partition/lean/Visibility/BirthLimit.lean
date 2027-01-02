module
public import Visibility.BirthKL

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Visibility.Star Real Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {T ε : ℝ}

/-- This controls the conditional cost of the fresh star. The old vertices
need not have a graph channel, and the prior may have unequal degrees. -/
theorem birth_kl_limit (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      ∀ {Y : Type} [Fintype Y] (K : Labels n L → FiniteLaw Y),
        sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m
          (fun Q => |M.birthKL t Q - M.psi t (emp Q)|) ≤ ε := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  have hb' := zero_lt_one.trans_le hb
  let c := max 2 (max b d⁻¹)
  have h₂ : 2 ≤ c := le_max_left _ _
  have hc : b ≤ c := (le_max_left b d⁻¹).trans (le_max_right _ _)
  have hdc : d⁻¹ ≤ c := (le_max_right b d⁻¹).trans (le_max_right _ _)
  have hc' := hb'.trans_le hc
  let A := 2*exp (T*b)*exp (T*c*4*b)
  have ha : 0 < A := by unfold A; positivity
  have hz := (tendsto_natCast_atTop_atTop.const_div_atTop (2*T^2+T)).const_mul (exp (T*c*b))
  rw [mul_zero] at hz
  filter_upwards [eventually_gt_atTop (0:ℕ),
    cavityError_small T b (Fintype.card L) (show 0 < ε / 2 / A by positivity)] with m hm he
  filter_upwards [small_eventually hT hb,he,hz.eventually_lt_const (half_pos hε)] with n hn hs hr
  intro _ t ht Y _ K
  have sm := hn.2.reduce (div_pos ht.1 hn.1)
    (div_le_div_of_nonneg_right ht.2 hn.1.le)
  apply (M.birth_entropy ht.1 hd sm hw hc hdc h₂ hm K).trans
  rw [← mul_assoc]
  apply le_trans _ (add_halves ε).le
  have ht' := ht.1
  have he' := ht.2
  apply add_le_add
  · have ha' : 2*exp (t*b)*exp (t*c*4*b) ≤ A := by unfold A; gcongr
    apply (mul_le_mul ha' (cavity_mono ht.1.le ht.2 hb'.le _ _ _)
      (cavityError_nonneg ht.1.le hb'.le _ _ _) ha.le).trans
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp hs
  · apply le_trans _ hr.le
    gcongr

end SBM
end Visibility
