module
public import Visibility.DirectionIndex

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

variable {ρ A : ℝ} (hρ : 0 < ρ)


def gainFactor (d b : ℝ) := 6*(b/d)/d

theorem project_gain (hd : 0 < d) (h : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (ho : Astra.Refines μ ν) {z u : Msg L} (hp : 0 < projRem M z u) :
    projRem M z u*gap ν μ (projectTest M hw z (direction M hp).val) ≤
      gainFactor d b*gap ν μ (markRem (gram M hw) z u) := by
  have he := relative_lower (gram M hw) (gap_positive ho) z u (mass M u/mass M z)
    (gram_ratio M hw hd h u z)
  rw [project_scale M hw hp,map_smul,smul_eq_mul] at he
  rw [projRem,div_mul_eq_mul_div,gainFactor,div_mul_eq_mul_div]
  have hi := project_nonneg M hw z (direction M hp).val
  have hn := gap_positive ho _ ((project_expansion M hw _ _).support hi)
  exact (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hn)
    hd (mass_min M (fun a i => (h a i).1) u)).trans
      (div_le_div_of_nonneg_right he hd.le)

def indexedTest (i : Directions L ρ A) :=
  projectTest M (weight_pos hρ i.1) i.2.1 i.2.2.2.val

def indexedRem (i : Directions L ρ A) :=
  projectRem M (weight_pos hρ i.1) i.2.1 i.2.2.2.val

theorem direction_estimate (hd : 0 < d) (h : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (v : Weights L ρ A) (ho : Astra.Refines μ ν) (z u : Msg L) (hp : 0 < projRem M z u) :
    ∃ i : Directions L ρ A, i.1 = v ∧
      projRem M z u * gap ν μ (indexedTest M hρ i) ≤
        gainFactor d b*gap ν μ (markRem (gram M (weight_pos hρ v)) z u) ∧
      ∀ j : Directions L ρ A, j.1 = v →
        projRem M z u * entry M ρ A (j,i) ≤ indexedRem M hρ j z u := by
  refine ⟨(v,z,u,direction M hp),rfl,project_gain M (weight_pos hρ v) hd h ho hp,?_⟩
  rintro ⟨y,x,y',k⟩ hy
  exact (project_identity M (weight_pos hρ y) x k.val hp).le

end Ordered
end Visibility
