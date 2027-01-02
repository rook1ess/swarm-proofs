module
public import Visibility.WitnessEstimate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

open Grow
def bpBudget (t b d : ℝ) (n m : ℕ) (f : C(Msg L,ℝ)) (C : ℝ) :=
  m*(2*(resSize t b ‖f‖)^2)/(n+1) +
  (costMove t b ‖f‖ C * (2/((n:ℝ)+1)+√(M.moveScale t b d n m)) +
    resSize t b ‖f‖ * √(exp (-t)*exp (t*(4*b^2))*M.rootScale t b n m f C))

/-- Finite simple graphs. With n+1 sites, the expected mean square residual at
the intensity corresponding to the remaining n sites is bounded explicitly. -/
theorem residual_rate (sm : Small (oldDensity n t/n) b) (hb : 1 ≤ b) {d : ℝ} (hd : 0 < d)
    (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) (hm : 0 < m)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v) :
    let s := oldDensity n t
    M.sampleEval t m (n+1) (fun μ => M.residual s f μ ^ 2) ≤ M.bpBudget s b d n m f C := by
  intro s
  have hs : 0 ≤ s := by
    simpa using ((lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr
      (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos).le
  have hu (a c) := (hw a c).2
  have h₁ := M.graph_split sm hu hm (F := localTest (M.witnessTest hs f) 0)
    (sq_nonneg (resSize s b ‖f‖)) (fun Q => M.witness_size hs hu f (vertex 0 Q) Q)
  have h₂ := M.graph_sqrt (n := n) s m (F := fun Q => M.rootTest s f Q - M.bpValue s (emp Q) f)
    (M.birth_quadratic sm hu hm (M.channel s) f hc hl)
  rw [← M.mean_residual_sq hs f t hm 0]
  apply (sub_le_iff_le_add.mp (abs_le.mp h₁).2).trans
  unfold bpBudget
  apply add_le_add le_rfl
  apply (sample_mono (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel s) m
    (M.witness_inspect sm hs hu f hc hl)).trans
  rw [sample_add,sample_mul,sample_add,Pin.sample_const _ _ _ _ hm,sample_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (M.mean_shift_sharp sm hb hd hw hm)) (cost_pos s b f hc))
    (mul_le_mul_of_nonneg_left h₂ (res_pos _ _ _))

end SBM
end Visibility
