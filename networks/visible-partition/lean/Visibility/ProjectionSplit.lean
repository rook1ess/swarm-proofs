module
public import Visibility.ProjectionMass

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open DegreeTest Matrix
variable {A L : Type*} [Fintype A] [Fintype L]
    {M : SBM L} {P : Mother A} {π : L → A}

theorem Extension.vanish_left (h : Extension P M π) (w : ℕ → ℝ) :
    residual P M π w * fundamental P M π w = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  have he := congrArg (fun x => tiltMass M w i * x * P.w (π j)) (h.centered w i)
  simp only [Finset.mul_sum,Finset.sum_mul,mul_zero,zero_mul] at he
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) he
  rw [residual_entry,fundamental,outer,Matrix.of_apply,Function.comp_apply]
  ring

theorem Extension.vanish_right (h : Extension P M π) (w : ℕ → ℝ) :
    fundamental P M π w * residual P M π w = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  have he := congrArg (fun x => tiltMass M w i * P.w (π i) * x) (h.centered w j)
  simp only [Finset.mul_sum,mul_zero] at he
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) he
  rw [residual_entry,fundamental,outer,Matrix.of_apply,Function.comp_apply,M.symmetric k j]
  ring

variable [DecidableEq L]

theorem Extension.trace_split (h : Extension P M π) (w : ℕ → ℝ) (k : ℕ) :
    idealCount M w k = leading P w ^ (k+3) + (residual P M π w ^ (k+3)).trace := by
  have he : transition M w = fundamental P M π w + residual P M π w := by
    rw [residual,add_sub_cancel]
  rw [idealCount,he,split_power (h.vanish_right w) (h.vanish_left w),Matrix.trace_add]
  congr 1
  rw [fundamental,outer_trace]
  exact congrArg (fun a => a^(k+3)) (h.mass w)

theorem parent_trace [DecidableEq A] (P : Mother A) (w : ℕ → ℝ) (k : ℕ) :
    idealCount P.parent w k = leading P w ^ (k+3) := by
  have he : residual P P.parent id w = 0 := by
    ext i j
    rw [residual_entry,Matrix.zero_apply]
    simp only [Mother.parent,id_eq,sub_self,mul_zero]
  rw [(parent_extension P).trace_split,he,zero_pow (by omega : k+3 ≠ 0),
    Matrix.trace_zero,add_zero]

end Weighted
end Visibility
