module
public import Visibility.ActionGap

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable {t : ℝ} {Y : Type*} [Fintype Y] (M : SBM L) (W : Side L Y)
  {j : ℕ} {μ ν : Law L} {F : (Fin k → L) → ℝ}

variable (hd : 0 < d) (hb : d ≤ b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hg : Box d b g)

def branch (w : Msg L) (F : (Fin k → L) → ℝ) : C(Msg L,ℝ) :=
  ∑ x, F x • (stochastic M hd hb hw (tilted hd hg w)).test hd
    (columnMean M (tilted hd hg w)) x

include hw in
theorem branch_bound (hr : 1 ≤ r) (D : Dual L) (w : Msg L) (hf : ∀ x, |F x| ≤ 1) :
    |D (branch M hd hb hw hg w F)| ≤ radius D hd b r * Mixer.contraction (d/b) r ^ k := by
  let P := stochastic M hd hb hw (tilted hd hg w)
  have hb' := hd.trans_le hb
  have h := P.test_bound D hd hb hr (div_nonneg hd.le hb'.le) ((div_le_one hb').mpr hb)
    (column_box M hw (tilted hd hg w)) k
  rw [branch,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro x _
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf x)

include hw in
theorem branch_eval {w z u : Msg L} (hj : Joined M w u z) (F : (Fin k → L) → ℝ) :
    M.link w u * listTest hd g F z = linearTest g w * branch M hd hb hw hg w F u := by
  simp only [branch,listTest,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_left_comm,test_insert M hd hb hw hg hj,mul_left_comm (linearTest g w)]

def branchPrice (g : L → ℝ) (t : ℝ) (v : Children L j) (y : Y) :=
  W.base.weight y * W.factor M t v y * linearTest g (W.message M t v y)

include hd hg in
theorem price_nonneg (t : ℝ) (v : Children L j) (y : Y) :
    0 ≤ branchPrice M W g t v y := by
  unfold branchPrice
  exact mul_nonneg (mul_nonneg (W.base.nonneg _) (W.factor_pos _ _ _ _).le)
    (hd.le.trans (range_mean hg _).1)

include hg in
theorem price_total (t : ℝ) (v : Children L j) :
    ∑ y, branchPrice M W g t v y ≤ M.mass t v * b := by
  have he : ∑ y, W.base.weight y * W.factor M t v y = M.mass t v := by
    have h (y : Y) : W.base.weight y * W.factor M t v y =
        M.mass t v * W.weight y (M.root t v) := by
      rw [Side.factor,Side.ratio]
      have hp := W.full y
      field_simp
    simp only [h,← Finset.mul_sum,W.total,mul_one]
  apply le_trans _ (congrArg (· * b) he).le
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (range_mean hg _).2
    (mul_nonneg (W.base.nonneg _) (W.factor_pos _ _ _ _).le)

def incoming (t : ℝ) (v : Children L j) (F : (Fin k → L) → ℝ) : C(Msg L,ℝ) :=
  ∑ y, branchPrice M W g t v y • branch M hd hb hw hg (W.message M t v y) F

theorem incoming_eval (t : ℝ) (i : Fin (j+1)) (v : Children L j) (u : Msg L)
    (F : (Fin k → L) → ℝ) :
    M.test t (W.kernelTest (listTest hd g F)) (insertChild i u v) =
    incoming M W hd hb hw hg t v F u := by
  rw [joint_test,expect,incoming,ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [W.factor_insert,ContinuousMap.smul_apply,smul_eq_mul,branchPrice,
    mul_assoc (W.factor ..),branch_eval M hd hb hw hg (joined_mark M W t i v y u)]
  ring

end ReplicaMetric
end Visibility
