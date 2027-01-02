module
public import Visibility.PositiveColumns

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable (M : SBM L) {w z : Msg L}

def Joined (w u z : Msg L) :=
  ∀ a, M.link w u * z.val a = w.val a * M.field a u

theorem join_mass (hd : 0 < d) (hg : Box d b g)
    {u : Msg L} (hj : Joined M w u z) :
    M.link w u * linearTest g z =
      linearTest g w * M.link (tilted hd hg w) u := by
  conv_rhs => rw [SBM.link,Finset.mul_sum]
  conv_lhs => rw [linearTest,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm,hj a,← mul_assoc (linearTest g w),ratio_weight]
  ring

theorem join_tilt (hd : 0 < d) (hg : Box d b g)
    {u : Msg L} (hj : Joined M w u z) :
    Joined M (tilted hd hg w) u (tilted hd hg z) := by
  intro a
  apply mul_left_cancel₀ (hd.trans_le (range_mean hg w).1).ne'
  rw [← mul_assoc,← join_mass M hd hg hj,mul_assoc,ratio_weight,← mul_assoc (linearTest g w),
    ratio_weight,mul_left_comm,hj a]
  ring

theorem test_insert (hd : 0 < d) (hb : d ≤ b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hg : Box d b g) {u : Msg L} (hj : Joined M w u z) (x : Fin k → L) :
    M.link w u * atom hd g x z =
    linearTest g w * (stochastic M hd hb hw (tilted hd hg w)).test hd
      (columnMean M (tilted hd hg w)) x u := by
  let w' := tilted hd hg w
  have hh (i) :
      (stochastic M hd hb hw w').output hd (columnMean M w') i u = ratio d g i z := by
    rw [mix_formula]
    apply (div_eq_iff (M.link_pos w' u).ne').mpr
    rw [mul_comm (ratio ..)]
    exact (join_tilt M hd hg hj i).symm
  change M.link w u * (linearTest g z * ∏ i, ratio d g (x i) z) =
    linearTest g w * (stochastic M hd hb hw w').test hd (columnMean M w') x u
  rw [← mul_assoc,join_mass M hd hg hj,mul_assoc,Mixer.test,
    ContinuousMap.mul_apply,ContinuousMap.prod_apply]
  simp only [hh]
  rw [price,ContinuousMap.coe_mk,column_link]

theorem joined_mark {Y : Type*} [Fintype Y] (W : Side L Y) (t : ℝ)
    (i : Fin (k+1)) (v : Children L k) (y : Y) (u : Msg L) :
    Joined M (W.message M t v y) u (W.message M t (insertChild i u v) y) := by
  intro a
  apply mul_left_cancel₀ (W.factor_pos M t v y).ne'
  rw [← mul_assoc,← W.factor_insert,W.factor_type,M.star_insert,
    ← mul_assoc (W.factor M _ _ _),W.factor_type,mul_assoc]

end ReplicaMetric
end Visibility
