module
public import Visibility.GroupsTasks
public import Visibility.TailsUnique
public import Visibility.TailsBelow

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Without a graph the data of a vertex are its own marks. What a channel below the
complete marks loses about another channel is then at most what it loses about the
label itself. -/

set_option linter.unusedSectionVars false

namespace SBM
open MeasureTheory Real
universe u v

section none
variable {L : Type u} [Fintype L] (M : SBM L)

/-- At density zero the tree is its root. -/
theorem bp_none (x : M.Domain) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂(M.iterateBP le_rfl x).val.toMeasure = f M.centre := by
  have h := (M.series le_rfl x.property hf).sum
  have h₀ : HasSum (fun k => pois 0 k*∫ v, M.test 0 f v ∂draws x.val k)
      (pois 0 0*∫ v, M.test 0 f v ∂draws x.val 0) := by
    apply hasSum_single 0
    intro k hk
    have : pois 0 k = 0 := by unfold pois; simp [hk]
    rw [this,zero_mul]
  refine (h.unique h₀).trans ?_
  have hp : pois 0 0 = 1 := by simp [pois]
  have ht (v : Children L 0) : M.test 0 f v = f M.centre := by
    have hs (a : L) : M.star 0 a v = M.prior.weight a := by unfold star; simp
    have hm : M.mass 0 v = 1 := by unfold mass; simp only [hs,M.prior.total]
    have hr : M.root 0 v = M.centre := Subtype.ext (funext fun a => by
      change M.star 0 a v/M.mass 0 v = M.prior.weight a
      rw [hs,hm,div_one])
    rw [test,hm,hr,one_mul]
  simp only [ht,hp,integral_const,probReal_univ,one_smul,one_mul]

theorem test_centre {Y Z : Type*} [Fintype Y] [Fintype Z] (W : Side L Y) (H : Side L Z) :
    W.test H.cost M.centre = Pin.condition W.kernel H.info M.prior := by
  refine Finset.sum_congr rfl fun y _ => ?_
  have h₁ : W.weight y M.centre = (M.prior.output W.kernel).weight y :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h₂ : H.cost (W.posterior y M.centre) = H.info (M.prior.posterior W.kernel y) := by
    rw [← H.coord_info]
    congr 1
    apply weights_ext
    intro a
    apply mul_left_cancel₀ (W.output_pos M.prior y).ne'
    rw [FiniteLaw.bayes,← h₁]
    exact (W.bayes y M.centre a).trans (mul_comm _ _)
  rw [h₁,h₂]

end none

variable {L : Type u} [Fintype L]

theorem marks_loss (M : SBM L) : MarksLoss.{u,v} M := by
  intro T hT a ha Y Z _ _ W H hW
  let r : Portion := ⟨0,le_rfl,zero_le_one⟩
  have h := Side.Below.at hW (s := 0) (T := T) le_rfl (zero_add T) hT.le r a (mul_zero T)
  have hf : M.iterateBP hT.le a = a := (M.iter_eq_iff hT.le a).mpr ha
  rw [M.blend_self r a,hf] at h
  have h₁ := M.average_whole H h.1
  have h₂ := W.psi_side M le_rfl a
  have h₃ := M.psi_whole hT.le a
  rw [hf] at h₃
  have h₄ : H.average (W.operator M le_rfl a).val = Pin.condition W.kernel H.info M.prior := by
    change ∫ u, H.cost u ∂(W.fuse (M.iterateBP le_rfl a).val).toMeasure = _
    rw [W.fuse_eval _ H.cost_cont,M.bp_none a (W.test_cont H.cost_cont),M.test_centre]
  rw [h₄] at h₁
  linarith [h.2]

end SBM
end Visibility
