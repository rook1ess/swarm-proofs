module
public import Visibility.EditBounds

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open Astra.Binary
variable (M : SBM L) (H : Side L Z) {A : Side (Labels n L) Y}
    {t b d T U : ℝ} (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

def outputFactor (T d b C : ℝ) := 1 + 2*(2*graphMoment T d b + graphMoment T d b*C)

theorem outputFactor_pos (T d b : ℝ) (hc : 0 ≤ C) : 0 < outputFactor T d b C := by
  unfold outputFactor graphMoment;positivity

include hd in
theorem marked_projection (hA : Edits A C) (hc : 0 ≤ C) (ht : t ≤ T) :
    VarianceBound (M.iid n) ((M.network sm (fun s j => (hw s j).2)).append A)
      (outputFactor T d b C) := by
  have hb := graph_extended M hd sm hw hA hc
  have hg : graphMoment t d b ≤ graphMoment T d b := by
    unfold graphMoment;gcongr
  intro F
  apply (hb.output M (by unfold graphMoment;positivity) F).trans
  apply mul_le_mul_of_nonneg_right _ (expect_nonneg _ fun _ => variance_nonneg _ _)
  unfold outputFactor;gcongr

theorem GramBound.result (h : GramBound A C) (hc : 0 ≤ C) (e : C ≤ D) :
    VarianceBound (M.iid n) A (1+2*D) := by
  intro F
  apply (h.output M hc F).trans
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left e zero_le_two))
    (expect_nonneg _ fun _ => variance_nonneg _ _)

include hd in
theorem two_batches [NeZero n] (hA : Edits A C) (hc : 0 ≤ C) (ht : t ≤ T)
    (hH : MomentBound H D) (hD : 0 ≤ D) (hu : (k:ℝ)/n ≤ U) :
    let G := M.network sm (fun s j => (hw s j).2)
    let E := later (G.append A) (site H n) k
    let K := outputFactor T d b (C*exp (U*D)*exp (U*D))
    VarianceBound (M.iid n) E K ∧ VarianceBound (M.iid n) (later E (site H n) k) K := by
  intro G E K
  let R := copies (site H n) k
  have he : 0 ≤ U := le_trans (by positivity) hu
  have hr : Edits R (exp (U*D)) := by
    apply (batch_edits H hH hD k).weaken
    rw [mul_comm (k:ℝ),mul_div_assoc,mul_comm U]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hD)
  have h₁ := hA.append hr
  have h₂ := h₁.append hr
  let C₀ := C*exp (U*D)*exp (U*D)
  have hx : Edits (A.append R) C₀ := h₁.weaken
    (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (mul_nonneg he hD)))
  have hp : 0 ≤ C₀ := by unfold C₀;positivity
  have iso := Side.Iso.assoc G A R
  have iso' := (iso.prod (Side.Iso.refl R)).trans (Side.Iso.assoc G (A.append R) R)
  have hg : graphMoment t d b ≤ graphMoment T d b := by unfold graphMoment;gcongr
  have hm : 2*graphMoment t d b + graphMoment t d b*C₀ ≤
      2*graphMoment T d b + graphMoment T d b*C₀ := by gcongr
  have hn : 0 ≤ 2*graphMoment t d b + graphMoment t d b*C₀ := by unfold graphMoment;positivity
  exact ⟨GramBound.result M ((graph_extended M hd sm hw hx hp).iso iso) hn hm,
    GramBound.result M ((graph_extended M hd sm hw h₂ hp).iso iso') hn hm⟩

end MarkFlow
end Visibility
