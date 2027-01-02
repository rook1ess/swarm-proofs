module
public import Visibility.LinkTransverse

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

variable {a : L → ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
  (ha : Box d b a)


def branchProbe (w : Msg L) : C(Msg L,ℝ) :=
  entropyPerspective ((Form.link M (tilted hd ha w)).multiply (linearTest a w))
    (Form.link M w) (fun u => mul_pos (hd.trans_le (range_mean ha w).1) (M.link_pos _ u))
    (M.link_pos w)

theorem branch_probe_eval {w u p : Msg L} (hj : ReplicaMetric.Joined M w u p) :
    M.link w u * entropyTest hd a p = branchProbe M hd ha w u := by
  rw [entropyTest_eval hd ha]
  change _ = M.link w u * Λ (linearTest a w*M.link (tilted hd ha w) u/M.link w u)
  rw [← join_mass M hd ha hj,mul_div_cancel_left₀ _ (M.link_pos w u).ne']

include hw in
theorem branch_probe_bound (h : Astra.Refines μ ν)
    (w : Msg L) (hj : ∀ u, ∃ p, ReplicaMetric.Joined M w u p) :
    |gap ν μ (branchProbe M hd ha w)| ≤ branchCost d b (Fintype.card L)*variation M μ ν := by
  apply perspective_upper M (gap_positive h)
  intro z u
  obtain ⟨p,hp⟩ := hj z
  have he : linearTest a w * M.link (tilted hd ha w) z / M.link w z = linearTest a p := by
    rw [← join_mass M hd ha hp,mul_div_cancel_left₀ _ (M.link_pos w z).ne']
  rw [he]
  exact scaled_upper M hd hw (range_mean ha w) (range_mean ha p)
    ((join_mass M hd ha hp).symm.trans (mul_comm _ _)) u

variable {Y : Type*} [Fintype Y] (W : Side L Y) {j : ℕ} {t : ℝ}

def insertedProbe (t : ℝ) (v : Children L j) :=
  ∑ y, (W.base.weight y*W.factor M t v y) • branchProbe M hd ha (W.message M t v y)

theorem inserted_probe_eval (t : ℝ) (v : Children L j) (i : Fin (j+1)) (u : Msg L) :
    M.test t (W.kernelTest (entropyTest hd a)) (insertChild i u v) =
    insertedProbe M hd ha W t v u := by
  rw [joint_test,expect,insertedProbe,ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [W.factor_insert,ContinuousMap.smul_apply,smul_eq_mul,
    mul_assoc (W.factor ..),branch_probe_eval M hd ha (joined_mark M W t i v y u),mul_assoc]

theorem branch_mass (t : ℝ) (v : Children L j) :
    ∑ y, W.base.weight y*W.factor M t v y = M.mass t v := by
  have h (y : Y) : W.base.weight y * W.factor M t v y =
      M.mass t v * W.weight y (M.root t v) := by
    rw [Side.factor,Side.ratio]
    have hp := W.full y
    field_simp
  simp only [h,← Finset.mul_sum,W.total,mul_one]

include hw in
theorem inserted_probe_bound (h : Astra.Refines μ ν) (ht : 0 ≤ t) (v : Children L j) :
    |gap ν μ (insertedProbe M hd ha W t v)| ≤
      exp t*b^j*(branchCost d b (Fintype.card L)*variation M μ ν) := by
  rw [insertedProbe,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hp := variation_nonneg M h
  have hb := (hd.trans_le (range_mean ha M.centre).1).trans_le (range_mean ha M.centre).2
  have hc : 0 ≤ branchCost d b (Fintype.card L)*variation M μ ν := by
    unfold branchCost
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (M.mass_upper (fun i j => (hw i j).2) ht v) hc)
  rw [← branch_mass M W,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  have hh := mul_nonneg (W.base.nonneg y) (W.factor_pos M t v y).le
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (branch_probe_bound M hd hw ha h _
    (fun u => ⟨_,joined_mark M W t 0 v y u⟩)) hh

end Ordered
end Visibility
