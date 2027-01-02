module
public import Visibility.SiteChord

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)


def attach (w u : Msg L) : Msg L :=
  ⟨fun a => w.val a * M.field a u / M.link w u,
    fun a => div_nonneg (mul_nonneg (w.property.1 a) (M.field_pos _ _).le) (M.link_pos _ _).le,
    by rw [← Finset.sum_div];exact div_self (M.link_pos w u).ne'⟩

theorem attach_cont :
    Continuous (fun z : Msg L × Msg L => attach M z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  exact (((coord_cont a).comp continuous_fst).mul
    ((M.field_cont a).comp continuous_snd)).div M.link_cont (fun z => (M.link_pos _ _).ne')

theorem attach_unique {w u x : Msg L} (h : ReplicaMetric.Joined M w u x) :
    x = attach M w u := by
  apply Subtype.ext
  funext a
  exact (eq_div_iff (M.link_pos w u).ne').mpr ((mul_comm _ _).trans (h a))

theorem attach_mark (i : Fin (k+1)) (t : ℝ) (v : Children L k) (y : Y) (u : Msg L) :
    W.message M t (insertChild i u v) y = attach M (W.message M t v y) u :=
  attach_unique M (joined_mark M W t i v y u)

def childAction (f : C(Msg L,ℝ)) : PairTest L :=
  ⟨fun z => M.link z.1 z.2 * f (attach M z.1 z.2),
    M.link_cont.mul (f.continuous.comp (attach_cont M))⟩

def childDiff (μ ν : Law L) (f : C(Msg L,ℝ)) :=
  partialMap (gap ν μ) (childAction M f)

theorem child_diff_eval (μ ν : Law L) (f : C(Msg L,ℝ)) (w : Msg L) :
    childDiff M μ ν f w =
      (∫ u, M.link w u * f (attach M w u) ∂ν.toMeasure) -
       ∫ u, M.link w u * f (attach M w u) ∂μ.toMeasure := rfl

theorem child_average (ν : Law L) (f : C(Msg L,ℝ)) (t : ℝ) (i : Fin (k+1)) (v : Children L k) :
    ∫ u, M.test t (W.kernelTest f) (insertChild i u v) ∂ν.toMeasure =
      W.base.expect (fun y => W.factor M t v y*
        (∫ u, (childAction M f).curry (W.message M t v y) u ∂ν.toMeasure)) := by
  simp only [joint_test,W.factor_insert,attach_mark,mul_assoc]
  have hc (y) : Continuous (fun u => W.factor M t v y*(M.link (W.message M t v y) u *
      f (attach M (W.message M t v y) u))) :=
    continuous_const.mul ((childAction M f).curry _).continuous
  rw [avg_integral W.base hc]
  exact expect_congr _ fun y => integral_const_mul _ _

theorem action_pivot (μ ν : Law L) (f : C(Msg L,ℝ)) (t : ℝ) (k : ℕ) :
    Pivot μ ν (M.test t (W.kernelTest f) (k := k+1))
      (M.test t (W.kernelTest (childDiff M μ ν f))) := by
  intro i v
  rw [child_average,child_average,← expect_sub,joint_test]
  exact expect_congr _ fun y => (mul_sub _ _ _).symm

theorem bp_moment (ht : 0 ≤ t) (hm : M.HasPrior μ) (f : C(Msg L,ℝ)) :
    Moment μ t (fun _ v => M.test t (W.kernelTest f) v)
      (Star.eval f (W.update M ht hm)) := by
  rw [Side.update,Star.eval,W.fuse_eval _ f.continuous]
  exact M.series ht hm (W.test_cont f.continuous)

theorem bp_chord (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (f : C(Msg L,ℝ)) :
    gap (W.update M ht hn) (W.update M ht hm) f =
      t*Star.eval (childDiff M μ ν f) (middle M W ht hm hn) :=
  marked_increment M W ht hm hn _ (bp_moment M W ht hm f) (bp_moment M W ht hn f)
    (action_pivot M W μ ν f t)

end Leaf
end Visibility
