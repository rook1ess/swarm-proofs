module
public import Visibility.GraphSlope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open GraphKL Astra.Binary

def rootStep (k : ℝ) (n : ℕ) := k / Real.sqrt n

theorem step_zero (k : ℝ) : Tendsto (rootStep k) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop k

theorem step_window (k t : ℝ) :
    Local t (fun n => t-rootStep k n) ∧ Local t (fun n => t+rootStep k n) := by
  constructor <;> refine ⟨k^2,?_⟩ <;> filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  all_goals
    have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
    simp only [rootStep,sub_right_comm t _ t,sub_self,zero_sub,neg_sq,add_sub_cancel_left,
      div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (mul_div_cancel₀ _ hp.ne').le

namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L)
  {b d t ε : ℝ}

/-- A local error bound that is uniform in the density. It compares the entropy of
the Bernoulli graph with the BP variational value. -/
def RootError (t : ℝ) :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s-t| ≤ δ →
    |M.entropy n s - M.F s| ≤ C/Real.sqrt n

def pinH (t : ℝ) (m n : ℕ) :=
  if h : 0 < n then
    have : NeZero n := ⟨h.ne'⟩
    M.pinnedH t m n
  else 0

theorem pinH_eq (t : ℝ) (m n : ℕ) [NeZero n] :
    M.pinH t m n = M.pinnedH t m n := by
  rw [pinH,dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne n))]

omit [DecidableEq L] in
theorem slope_small (ht : 0 < t) (hd : 0 < d) (hb : 1 ≤ b) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ u, 0 < u → u ≤ t →
      Small (u/n) b ∧ slopeCost (L := L) d b u m n ≤ ε := by
  let a := width d b * b / 2
  have hm : Tendsto (fun m : ℕ => a * ((Fintype.card L:ℝ) / Real.sqrt m)) atTop (𝓝 0) := by
    simpa only [rootStep,mul_zero] using (step_zero (Fintype.card L:ℝ)).const_mul a
  filter_upwards [hm.eventually_lt_const (by positivity : 0 < ε/3)] with m hm'
  have h₁ := tendsto_natCast_atTop_atTop.const_div_atTop ((2*b+1)^2/2)
  have h₂ := tendsto_natCast_atTop_atTop.const_div_atTop (t*edgeCost d b)
  filter_upwards [small_eventually ht hb,h₁.eventually_lt_const (by positivity : 0 < ε/3),
    h₂.eventually_lt_const (by positivity : 0 < ε/3)] with n hn ha hc u hu hut
  refine ⟨hn.2.reduce (div_pos hu hn.1) (div_le_div_of_nonneg_right hut hn.1.le),?_⟩
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hut hn.1.le)
    (cost_pos hd (zero_lt_one.trans_le hb)).le
  rw [div_mul_eq_mul_div t] at hh
  have hh' : (2*b+1)^2/(2*n) ≤ ε/3 := by rw [← div_div]; exact ha.le
  unfold slopeCost samplingCost
  unfold a at hm'
  linarith

omit [DecidableEq L] in
theorem pin_cost_small (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m*(Fintype.card L:ℝ)/n ≤ 1/Real.sqrt n := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((m:ℝ)*Fintype.card L)),eventually_gt_atTop (0:ℕ)] with n hn hp
  have hnp := Nat.cast_pos (α := ℝ) |>.mpr hp
  rw [div_le_div_iff₀ hnp (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))

end SBM
end Visibility
