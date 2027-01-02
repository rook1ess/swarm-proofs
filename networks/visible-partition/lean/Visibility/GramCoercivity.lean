module
public import Visibility.ProjectGain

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


theorem indexed_square (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Weights L ρ A, ∀ {μ ν : Law L}, Astra.Refines μ ν →
    variation M μ ν ^ 2 ≤ C * pair (gap ν μ) (gap ν μ)
      (entropyPair (gram M (weight_pos hρ v))) := by
  obtain ⟨d,b,hd,hb,h⟩ := M.two_sided_bound
  have hg : 0 < gainFactor d b := by unfold gainFactor;positivity
  obtain ⟨K,hK,hc⟩ := gap_square_control (L := L) (entry M ρ A) (entry_cont M hρ A)
    (entry_positive M hρ) (entry_nonneg M hρ)
  refine ⟨K*gainFactor d b,mul_pos hK hg,?_⟩
  intro v μ ν ho
  let G := gram M (weight_pos hρ v)
  have hf := (probe_expansion G μ ν).scale (gainFactor d b)
  have h₁ (i : Directions L ρ A) : Expansion (indexedTest M hρ i) (indexedRem M hρ i) :=
    project_expansion _ _ _ _
  have h₂ (i : Directions L ρ A) (z u : Msg L) : 0 ≤ indexedRem M hρ i z u :=
    project_nonneg _ _ _ _ z u
  have he := hc {i | i.1 = v} (gap ν μ) (gap_positive ho) _ _ _ _ _ _
    (projective_expansion M) hf h₁ (proj_nonneg M)
    (fun z u => mul_nonneg hg.le (rem_nonnegative G ho z u)) h₂
    (direction_estimate M hρ hd h v ho)
  rw [map_smul,smul_eq_mul,gap_eval_pair,← mul_assoc] at he
  exact he

/-- The constant is uniform in the positive diagonal weights and both ordered laws. -/
theorem gram_square (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : L → ℝ) (hw : ∀ i, w i ∈ Set.Icc ρ A),
    ∀ {μ ν : Law L}, Astra.Refines μ ν →
    variation M μ ν ^ 2 ≤ C * pair (gap ν μ) (gap ν μ)
      (entropyPair (gram M (fun i => hρ.trans_le (hw i).1))) := by
  obtain ⟨C,hC,h⟩ := indexed_square M hρ A
  exact ⟨C,hC,fun w hw _ _ ho => h (fun i => ⟨w i,hw i⟩) ho⟩

end Ordered
end Visibility
