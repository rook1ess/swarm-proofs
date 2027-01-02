module
public import Visibility.ChildTerm

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable [Nonempty L] {ρ A : ℝ}


universe v

theorem single_factor (ht : 0 ≤ t) (hT : t ≤ T) :
    t ≤ exp T * pois t 1 := by
  simp only [pois,pow_one,Nat.factorial_one,Nat.cast_one,div_one,← mul_assoc,← exp_add]
  exact le_mul_of_one_le_left ht (one_le_exp (by linarith : 0 ≤ T + -t))

omit [Nonempty L] in
theorem child_gain (T : ℝ) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
    ∀ {μ ν : Law L} (hm : M.HasPrior μ) (hn : M.HasPrior ν), Astra.Refines μ ν →
      t * variation M μ ν ^ 2 ≤ K *
        gap (W.update M ht hn) (W.update M ht hm) (probeGap M μ ν) := by
  have : Nonempty L := M.inhabited
  obtain ⟨K,hK,h⟩ := weighted_square.{v} M T hc
  refine ⟨K*exp T,by positivity,?_⟩
  intro t ht ht' Y _ W hw μ ν hm hn ho
  have he := h t ⟨ht,ht'⟩ W ho hw
  rw [← child_energy M W hm hn] at he
  have hl := restrict_update M W ht hm hn ho (probeGap M μ ν) (M.probe_diff_supported ho)
  calc
    _ ≤ exp T * pois t 1 * variation M μ ν ^ 2 :=
      mul_le_mul_of_nonneg_right (single_factor ht ht') (sq_nonneg _)
    _ ≤ exp T * pois t 1 * (K * gap ν μ (oneTest M W t (probeGap M μ ν))) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg (exp_pos _).le (pois_nonneg ht _))
    _ = K * exp T * (pois t 1 * gap ν μ (oneTest M W t (probeGap M μ ν))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

omit [Nonempty L] in
theorem pair_eval (σ τ μ ν : Law L) :
    gap σ τ (probeGap M μ ν) = pair (gap σ τ) (gap ν μ) (entropyPair M) := rfl

omit [Nonempty L] in
theorem gap_ordered (h : Astra.Refines μ ν) {σ τ : Law L} (k : Astra.Refines σ τ) :
    0 ≤ pair (gap τ σ) (gap ν μ) (entropyPair M) :=
  gap_positive k (probeGap M μ ν) (M.probe_diff_supported h)

end Ordered
end Visibility
