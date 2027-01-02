module
public import Visibility.ChordIntegral

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)


theorem bp_integral_sum (ht : 0 ≤ t) (μ ν : Law L) (g : C(Msg L,ℝ)) :
    HasSum (fun k => ∫ s, pois t k*(∫ v, M.test t g v ∂draws (chord μ ν s) k) ∂interval)
      (∫ s, M.bpValue t (chord μ ν s) g ∂interval) := by
  obtain ⟨a,ha,h⟩ := M.uniform_test t g
  apply interval_sum _ ha (fun k s => h k t ⟨ht,le_rfl⟩ (chord μ ν s))
  exact fun k => continuous_const.mul ((draws_cont (M.test_cont t g.continuous)).comp
    (chord_cont μ ν))

theorem series_increment (ht : 0 ≤ t) {A B : ℝ} {F : Observable L} (g : C(Msg L,ℝ))
    (ha : Moment μ t F A) (hb : Moment ν t F B)
    (hp : ∀ k : ℕ, Pivot μ ν (F (k+1)) (M.test t g)) :
    B-A = t*(∫ s, M.bpValue t (chord μ ν s) g ∂interval) := by
  have h₀ : draws ν 0 = draws μ 0 := by
    unfold draws
    congr 1
    funext i
    exact Fin.elim0 i
  have hs := (hasSum_nat_add_iff' 1).mpr (hb.sum.sub ha.sum)
  simp only [Finset.sum_range_one,h₀,sub_self,sub_zero] at hs
  apply hs.unique
  apply ((bp_integral_sum M ht μ ν g).mul_left t).congr_fun
  intro k
  exact poisson_increment (t := t) (ha.cont _) (M.test_cont _ g.continuous) (hp k)

variable (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)

def onChord (s : ℝ) := W.update M ht (chord_prior M hm hn s)

theorem on_chord_cont : Continuous (onChord M W ht hm hn) := by
  let x : ℝ → M.Domain := fun s => ⟨_,chord_prior M hm hn s⟩
  have hc : Continuous x := (chord_cont μ ν).subtype_mk _
  exact continuous_subtype_val.comp ((W.operator_cont M ht).comp hc)

theorem on_chord_eval (s : ℝ) (g : C(Msg L,ℝ)) :
    M.bpValue t (chord μ ν s) (W.kernelTest g) = Star.eval g (onChord M W ht hm hn s) := by
  rw [SBM.bpValue_eq M ht (chord_prior M hm hn s),onChord,Side.update,Star.eval,
    Side.fuse_eval _ _ g.continuous]
  rfl

theorem on_chord_weak : WeakFamily interval (onChord M W ht hm hn) := by
  intro f
  exact Integrable.of_bound ((Star.eval_cont f).comp
    (on_chord_cont M W ht hm hn)).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs];exact eval_absolute _ _)

def middle := (on_chord_weak M W ht hm hn).mean

theorem middle_prior : M.HasPrior (middle M W ht hm hn) :=
  (on_chord_weak M W ht hm hn).prior M fun s => W.update_prior M ht (chord_prior M hm hn s)

theorem marked_increment {A B : ℝ} {F : Observable L} (g : C(Msg L,ℝ))
    (ha : Moment μ t F A) (hb : Moment ν t F B)
    (hp : ∀ k : ℕ, Pivot μ ν (F (k+1)) (M.test t (W.kernelTest g))) :
    B-A = t*Star.eval g (middle M W ht hm hn) := by
  rw [series_increment M ht _ ha hb hp,middle,WeakFamily.eval]
  exact congrArg (t*·) (integral_congr_ae
    (Eventually.of_forall fun s => on_chord_eval M W ht hm hn s g))

end Leaf
end Visibility
