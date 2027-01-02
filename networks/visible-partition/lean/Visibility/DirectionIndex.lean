module
public import Visibility.GramTest

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

variable {w : L → ℝ} (hw : ∀ i, 0 < w i)


abbrev Weights (L : Type*) (ρ A : ℝ) := L → Set.Icc ρ A

abbrev Directions (L : Type*) [Fintype L] (ρ A : ℝ) :=
  Weights L ρ A × Msg L × Msg L × Direction L

variable {ρ A : ℝ} (hρ : 0 < ρ)

def weight (w : Weights L ρ A) (i : L) := (w i).val

include hρ in
omit [Fintype L] in
theorem weight_pos (w : Weights L ρ A) (i : L) : 0 < weight w i :=
  hρ.trans_le (w i).property.1

def entry (ρ A : ℝ) (p : Directions L ρ A × Directions L ρ A) :=
  coefficient M (weight p.1.1) p.1.2.1 p.1.2.2.2.val
    p.2.2.1 p.2.2.2.1 p.2.2.2.2.val

include hρ in
theorem entry_positive (i : Directions L ρ A) : 0 < entry M ρ A (i,i) :=
  coefficient_pos M (weight_pos hρ _) _ _ _

include hρ in
theorem entry_nonneg (i : Directions L ρ A × Directions L ρ A) : 0 ≤ entry M ρ A i :=
  coefficient_nonneg M (weight_pos hρ _) _ _ _ _ _

include hρ in
theorem weighted_ne (w : Weights L ρ A) (x y : Msg L) :
    dot (weight w) (vec M x) (vec M y) ≠ 0 := by
  rw [← gram_link M (weight_pos hρ w)]
  exact ((gram M (weight_pos hρ w)).link_pos _ _).ne'

@[fun_prop] theorem vec_cont : Continuous (vec M) :=
  continuous_pi fun i => M.field_cont i

@[fun_prop] theorem mass_cont : Continuous (mass M) := (mass_form M).cont

@[fun_prop] theorem dot_cont {X : Type*} [TopologicalSpace X] {a x y : X → L → ℝ}
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => dot (a z) (x z) (y z)) := by
  unfold dot
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp ha).mul ((continuous_apply i).comp hx)).mul
      ((continuous_apply i).comp hy)

omit [Fintype L] in
@[fun_prop] theorem weight_cont : Continuous (weight (L := L) (ρ := ρ) (A := A)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

include hρ in
theorem entry_cont (A : ℝ) : Continuous (entry M ρ A) := by
  unfold entry coefficient angle
  fun_prop (disch := first | exact weighted_ne M hρ _ _ _ | intro x; exact weighted_ne M hρ _ _ _)

end Ordered
end Visibility
