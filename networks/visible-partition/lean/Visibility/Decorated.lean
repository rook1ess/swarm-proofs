module
public import Visibility.ScoreOsc

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Astra.Binary Real Function
variable {L Y : Type*} [Fintype L] [Fintype Y] {n : ℕ} (W : Side L Y) (M : SBM L)
    {t b d D : ℝ}

def decorated : SBM (L × Y) where
  prior := M.prior.bind W.kernel
  full _ := mul_pos (M.full _) (W.positive _ _)
  kernel u v := M.kernel u.1 v.1
  positive _ _ := M.positive _ _
  symmetric _ _ := M.symmetric _ _

def marks (z : Sample n (L × Y)) : (Fin n → Y) × Graph n := (Prod.snd ∘ z.1,z.2)

def data (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :=
  (W.column n).append (M.network sm hu)

theorem data_mean (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : (Fin n → Y) × Graph n → ℝ) :
    ((W.decorated M).joint n t).expect (fun z => f (marks z)) =
      ((M.iid n).output (W.data M sm hu).kernel).expect f := by
  rw [Model.joint,expect_bind,expect,← (zipEquiv n L Y).sum_comp,Fintype.sum_prod_type,
    output_expect,expect]
  apply Finset.sum_congr rfl
  intro x _
  change _ = (M.iid n).weight x * (((W.column n).kernel x).bind (fun _ => M.channel t x)).expect f
  rw [expect_bind,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have he : ((W.decorated M).iid n).weight (zipEquiv n L Y (x,y)) =
      (M.iid n).weight x * ((W.column n).kernel x).weight y :=
    Finset.prod_mul_distrib (s := Finset.univ) (f := fun i => M.prior.weight (x i))
      (g := fun i => (W.kernel (x i)).weight (y i))
  rw [he,mul_assoc]
  rfl

omit [Fintype L] in
theorem column_osc (hD : ∀ a y, |W.direct a y| ≤ D) (x : Labels n L) :
    Osc ((W.column n).direct x) (fun _ => 2*D) :=
  prod_score (fun i => W.kernel (x i)) (fun _ => W.base)
    (fun _ => W.positive _) (fun _ => W.full) (fun _ => hD _)

theorem data_changes (hd : 0 < d) (hd' : d ≤ 1) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hD : 0 < D) (h : ∀ a y, |W.direct a y| ≤ D)
    (P : FiniteLaw (Labels n L)) :
    Changes (fun z : Sample n (L × Y) =>
      (W.data M sm (fun a i => (hw a i).2)).score P (marks z))
      (2*(D+GraphKL.width d b)) := by
  let N := M.network sm (fun a i => (hw a i).2)
  have h₀ := GraphKL.width_pos hd sm.hpos
  constructor
  · intro z g i a c
    apply score_stable
    intro x
    change |((W.column n).append N).direct x (_,Function.update g i a) -
      ((W.column n).append N).direct x (_,Function.update g i c)| ≤ _
    rw [direct_append,direct_append,add_sub_add_left_eq_sub]
    exact (M.net_osc hd hd' sm hw x g i a c).trans (by linarith)
  · intro g z i a c
    apply score_stable
    intro x
    change |((W.column n).append N).direct x (Prod.snd ∘ Function.update z i a,g) -
      ((W.column n).append N).direct x (Prod.snd ∘ Function.update z i c,g)| ≤ _
    rw [Function.comp_update,Function.comp_update,direct_append,direct_append,
      add_sub_add_right_eq_sub]
    exact (W.column_osc h x (Prod.snd ∘ z) i a.2 c.2).trans (by linarith)

end Side
end Visibility
