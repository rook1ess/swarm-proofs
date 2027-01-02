module
public import Visibility.DensityTransport

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

open Grow
def empiricalBudget (t b d : ℝ) (n m : ℕ) (f : C(Msg L,ℝ)) (C : ℝ) :=
  2*M.bpBudget (oldDensity n t) b d n m f C +
  2*((‖f‖+2*C)*(2*b*exp (t*b)*(t/(n+1))))^2

theorem empirical_bp (ht : 0 < t) (sm : Small (oldDensity n t/n) b) (hb : 1 ≤ b)
    {d : ℝ} (hd : 0 < d) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) (hm : 0 < m)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v) :
    M.sampleEval t m (n+1) (fun μ => M.residual t f μ ^ 2) ≤ M.empiricalBudget t b d n m f C := by
  have hs := old_pos ht (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hst : oldDensity n t ≤ t := sub_nonneg.mp (by rw [old_gap]; positivity)
  have h (μ : Law L) : M.residual t f μ ^ 2 ≤ 2*M.residual (oldDensity n t) f μ ^ 2 +
      2*((‖f‖+2*C)*(2*b*exp (t*b)*(t/(n+1))))^2 := by
    have he := M.density_move hs.le hst sm.hpos.le (fun a i => (hw a i).2) f hc hl μ
    rw [old_gap] at he
    have hh := sq_le_sq.mpr (he.trans (le_abs_self _))
    unfold residual
    linarith only [hh,sq_nonneg (Visibility.Star.eval f μ - 2*M.bpValue (oldDensity n t) μ f + M.bpValue t μ f)]
  have h' := M.residual_rate sm hb hd hw hm f hc hl
  dsimp only at h'
  rw [M.sample_eval] at h' ⊢
  apply (sample_mono _ _ _ _ _ (fun Q => h (emp Q))).trans
  rw [sample_add,sample_mul,Pin.sample_const _ _ _ _ hm]
  exact add_le_add (mul_le_mul_of_nonneg_left h' two_pos.le) le_rfl

end SBM
end Visibility
