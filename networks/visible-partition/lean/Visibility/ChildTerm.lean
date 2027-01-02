module
public import Visibility.ChildFactor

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


open SBM

def oneTest (t : ℝ) (F : C(Msg L,ℝ)) : C(Msg L,ℝ) :=
  ⟨fun u => M.test t (W.test F) (single u),
    (M.test_cont t (W.test_cont F.continuous)).comp
      (continuous_pi fun _ => continuous_id)⟩

theorem child_sum (hm : M.HasPrior μ) (hn : M.HasPrior ν) (t : ℝ) :
    oneTest M W t (probeGap M μ ν) =
      ∑ y, floorWeight W y • probeGap (childGram M W t y) μ ν := by
  ext u
  rw [ContinuousMap.sum_apply]
  change M.mass t (single u) * W.test (probeGap M μ ν) (M.root t (single u)) = _
  rw [Side.test,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [ContinuousMap.smul_apply,smul_eq_mul,child_probe M W hm hn,childMass,← mul_assoc (floorWeight W y),
    mul_div_cancel₀ _ (floor_positive W y).ne']
  exact (mul_assoc _ _ _).symm

theorem child_energy (hm : M.HasPrior μ) (hn : M.HasPrior ν) (t : ℝ) :
    gap ν μ (oneTest M W t (probeGap M μ ν)) =
      ∑ y, floorWeight W y * pair (gap ν μ) (gap ν μ)
        (entropyPair (childGram M W t y)) := by
  rw [child_sum M W hm hn,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,gap_eval_pair]

omit [Nonempty L] in
theorem restrict_update (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (h : Astra.Refines μ ν) (F : C(Msg L,ℝ)) (hf : Supported F) :
    pois t 1 * gap ν μ (oneTest M W t F) ≤
      gap (W.update M ht hn) (W.update M ht hm) F := by
  have hs := W.preserves hf
  have hsum := ((M.series ht hn hs.1).sum).sub (M.series ht hm hs.1).sum
  have hpos (k : ℕ) :
      0 ≤ pois t k * (∫ v, M.test t (W.test F) v ∂draws ν k) -
        pois t k * (∫ v, M.test t (W.test F) v ∂draws μ k) :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (M.test_order (m := fun _ : Fin k => μ) (p := fun _ => ν) (fun _ => h) t hs)
      (pois_nonneg ht _))
  have hh := (hsum.summable.le_tsum 1 (fun k _ => hpos k)).trans_eq hsum.tsum_eq
  rw [single_integral _ (M.test_cont t hs.1),single_integral _ (M.test_cont t hs.1),
    ← mul_sub] at hh
  rw [gap_eval,gap_eval,Side.update,Side.update,Side.fuse_eval _ _ F.continuous,
    Side.fuse_eval _ _ F.continuous]
  exact hh

end Ordered
end Visibility
