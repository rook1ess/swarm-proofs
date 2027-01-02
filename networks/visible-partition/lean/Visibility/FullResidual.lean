module
public import Visibility.FullRisk

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

def deletedCap (t b d ρ : ℝ) (n : ℕ) (f : C(Msg L,ℝ)) (C D : ℝ) :=
  let A := cavityCap M t b ρ n D
  W.changeFactor t b f C * (2/((n:ℝ)+1) + √(((Fintype.card L:ℝ)^2*coordScale t b d ρ)*A)) +
    W.valueSize t b f * √(W.rootCharge t b f C*A)

theorem deleted_residual (ht : 0 < t) (sm : Small (oldDensity n t/n) b) (hb : 1 ≤ b)
    (hd : 0 < d) (hp : 0 < ρ) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C)
    (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v) :
    let s := oldDensity n t
    W.fullEval M (n := n+1) t (fun P => W.discrepancy M s f (emp P) ^ 2) ≤
    W.deletedCap M s b d ρ n f C (W.meanDependence M t (n+1)) := by
  intro s
  have hs := old_pos ht (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hu (a i) := (hw a i).2
  rw [← W.full_witness M t s f 0,W.full_split M sm hu]
  apply (W.full_mono M s (W.challenge_bound M sm hs.le hu f hc hl)).trans
  rw [full_add,full_mul,full_add,full_const,full_mul]
  have h₁ := W.full_sqrt M s (F := W.displacement M (n := n) s)
    (W.full_displacement M ht sm hb hd hp hw hρ)
  have h₂ := W.full_sqrt M s (F := W.mismatch M (n := n) s f)
    (W.full_birth M ht sm hd hp hw hρ f hc hl)
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((W.full_mono M s (fun Q => le_abs_self (W.displacement M s Q))).trans h₁))
    (W.change_pos _ _ f hc)) (mul_le_mul_of_nonneg_left h₂ (W.value_pos _ _ f))

def residualCap (t b d ρ : ℝ) (n : ℕ) (f : C(Msg L,ℝ)) (C D : ℝ) :=
  2*W.deletedCap M (oldDensity n t) b d ρ n f C D +
    2*((‖W.kernelTest f‖+2*(‖f‖+2*C)) * (2*b*exp (t*b)*(t/(n+1))))^2

/-- Finite-volume BP equation in mean square under the full posterior.
No thinning of the side channel or pinning of any true labels. -/
theorem full_residual (ht : 0 < t) (sm : Small (oldDensity n t/n) b) (hb : 1 ≤ b)
    (hd : 0 < d) (hp : 0 < ρ) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C)
    (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v) :
    W.fullEval M (n := n+1) t (fun P => W.discrepancy M t f (emp P) ^ 2) ≤
    W.residualCap M t b d ρ n f C (W.meanDependence M t (n+1)) := by
  let s := oldDensity n t
  have hs := old_pos ht (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hst : oldDensity n t ≤ t := sub_nonneg.mp (by rw [old_gap]; positivity)
  have he (P : FiniteLaw (Labels (n+1) L)) :
      W.discrepancy M t f (emp P) ^ 2 ≤ 2*W.discrepancy M s f (emp P) ^ 2 +
        2*((‖W.kernelTest f‖+2*(‖f‖+2*C)) * (2*b*exp (t*b)*(t/(n+1))))^2 := by
    have hg := M.density_move hs.le hst sm.hpos.le (fun a i => (hw a i).2)
      (W.kernelTest f) (by positivity : 0 ≤ ‖f‖+2*C) (W.test_lip f hc hl) (emp P)
    rw [old_gap] at hg
    have hh := sq_le_sq.mpr (hg.trans (le_abs_self _))
    unfold discrepancy prediction s
    linarith only [hh,sq_nonneg (Visibility.Star.eval f (emp P) -
      2*M.bpValue (oldDensity n t) (emp P) (W.kernelTest f) + M.bpValue t (emp P) (W.kernelTest f))]
  apply (W.full_mono M t he).trans
  rw [full_add,full_mul,full_const]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (W.deleted_residual M ht sm hb hd hp hw hρ f hc hl) two_pos.le) le_rfl

end Side
end Visibility
