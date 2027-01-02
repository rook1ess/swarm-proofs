module
public import Visibility.MatchedMass
public import Visibility.RateLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open RecoveryFit
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) {j : ℕ} (π : Grouping L (Fin j))

def edgeWeight (i l : L) := M.prior.weight i * M.prior.weight l * M.kernel i l

theorem total_prior (c : Fin j) :
    total π.val M.prior.weight c = (M.quotient π).prior.weight c := by
  rw [RecoveryFit.total,fiber,Finset.sum_filter]
  rfl

theorem total_block (c a : Fin j) :
    block π.val M.edgeWeight c a = (M.quotient π).edgeWeight c a := by
  let P := M.coarsePrior π
  have hc : 0 < P.weight c := M.coarse_pos π c
  have ha : 0 < P.weight a := M.coarse_pos π a
  change _ = P.weight c * P.weight a *
    (M.within π c).expect (fun i => (M.within π a).expect (fun l => M.kernel i l))
  simp only [block,fiber,Finset.sum_filter,expect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : π.val i = c
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ = P.weight c * P.weight a *
      (M.part π c i/P.weight c * (M.part π a l/P.weight a * M.kernel i l))
    by_cases hl : π.val l = a
    · simp only [edgeWeight,part,ite_eq_left hi,ite_eq_left hl]
      field_simp
    · simp [part,hl]
  · simp [within,part,hi]

theorem quotient_bound (ρ : Grouping L C) {b : ℝ} (hu : ∀ i l, M.kernel i l ≤ b) (a c : C) :
    (M.quotient ρ).kernel a c ≤ b := by
  apply le_trans _ ((M.within ρ a).expect_const b).le
  exact expect_mono _ fun i => ((M.within ρ c).expect_mono (hu i)).trans_eq (expect_const _ b)

end SBM

namespace RecoveryFit
variable {x y x' y' u u' p b r s : ℝ}

theorem kernel_error
    (hx : p ≤ x) (hy : p ≤ y) (hp : 0 < p)
    (hy' : |y| ≤ 1) (hx' : |x'| ≤ 1) (hu' : |u'| ≤ b)
    (h₁ : |x-x'| ≤ r) (h₂ : |y-y'| ≤ r)
    (h : |x*y*u-x'*y'*u'| ≤ s) :
    |u'-u| ≤ (s+(r+r)*b)/p^2 := by
  have he : |x*y-x'*y'| ≤ r+r := by
    rw [show x*y-x'*y' = (x-x')*y + x'*(y-y') by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans h₁)
      ((mul_le_of_le_one_left (abs_nonneg _) hx').trans h₂)
  rw [abs_sub_comm,le_div_iff₀ (sq_pos_of_pos hp),mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right (show p^2 ≤ x*y from
    (sq p).le.trans (mul_le_mul hx hy hp.le (hp.le.trans hx))) (abs_nonneg _))
  rw [← abs_of_pos (mul_pos (hp.trans_le hx) (hp.trans_le hy)),← abs_mul,
    show x*y*(u-u') = x*y*u-x'*y'*u' - (x*y-x'*y')*u' by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add h (mul_le_mul he hu' (abs_nonneg _) ((abs_nonneg _).trans he))

end RecoveryFit
end Visibility
