module
public import Visibility.FixedSupport

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

theorem increment_upper {D : ℕ → ℝ} {a ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n in atTop, D (n+1) - D n ≤ a) :
    ∀ᶠ n in atTop, D n / n ≤ a + ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let C := D N - N*a
  have hb (n : ℕ) (hn : N ≤ n) : D n ≤ n*a+C := by
    induction n, hn using Nat.le_induction with
    | base => unfold C;linarith
    | succ k hk ih => rw [Nat.cast_succ]; linarith [hN k hk]
  have he := (tendsto_natCast_atTop_atTop.const_div_atTop C).eventually_lt_const hε
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ),he] with n hn hp hh
  have hp' := Nat.cast_pos (α := ℝ) |>.mpr hp
  rw [div_le_iff₀ hp']
  linarith [hb n hn,(div_lt_iff₀ hp').mp hh]

namespace SBM
open Grow Pin GraphKL Astra.Binary
variable {L : Type*} [Fintype L] (M : SBM L) {t ε : ℝ}

theorem entropy_nonneg_eventually (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ M.entropy n t := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  filter_upwards [small_eventually ht hb] with n hn
  rw [Model.entropy,GraphKL.price_eq _ hn.2.domain]
  apply div_nonneg _ hn.1.le
  unfold price
  rw [← Model.channel_eq]
  exact kl_nonneg (M.positive_output hn.2 (fun a i => (hw a i).2) _) (null_pos hn.2.domain)

variable [DecidableEq L]
def pinnedCost (t : ℝ) (m n : ℕ) :=
  if h : 0 < n then
    have : NeZero n := ⟨h.ne'⟩
    M.pinCost t m n
  else 0

theorem pinnedCost_eq (t : ℝ) (m n : ℕ) [NeZero n] :
    M.pinnedCost t m n = M.pinCost t m n := by
  rw [pinnedCost,dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne n))]

theorem increment_F (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      M.pinnedCost t m (n+1) - M.pinnedCost t m n ≤ M.F t + ε := by
  filter_upwards [M.cavity_step ht (half_pos hε),
    M.potential_upper ht (old_tendsto t) (half_pos hε)] with m ha hb
  filter_upwards [eventually_gt_atTop (0:ℕ),ha,hb] with n hn h h'
  have : NeZero n := ⟨hn.ne'⟩
  rw [pinnedCost_eq,pinnedCost_eq]
  have hh := @h this
  apply hh.trans
  linarith

omit [DecidableEq L] in
theorem entropy_upper (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, M.entropy n t ≤ M.F t + ε := by
  classical
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop (0:ℕ)).and (M.increment_F ht (half_pos hε))).exists
  filter_upwards [small_eventually ht hb,increment_upper (half_pos hε) he] with n hn hl
  have : NeZero n := ⟨(Nat.cast_pos.mp hn.1).ne'⟩
  rw [pinnedCost_eq] at hl
  have hh := (M.pinCost_bound hd hn.2 hw hm).1
  apply le_trans _ (by linarith : M.pinCost t m n / (n:ℝ) ≤ M.F t + ε)
  rw [le_div_iff₀ hn.1,mul_comm]
  exact sub_nonneg.mp hh

omit [DecidableEq L] in
/-- Upper bound for the original unpinned Bernoulli graph, without a
convergence or approximation hypothesis. -/
theorem entropy_limsup (ht : 0 < t) :
    limsup (fun n => M.entropy n t) atTop ≤ M.F t := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (M.entropy_nonneg_eventually ht))
    (M.entropy_upper ht hε)

end SBM
end Visibility
