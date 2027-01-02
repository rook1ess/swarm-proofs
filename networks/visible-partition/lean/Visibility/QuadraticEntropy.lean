module
public import Visibility.PairAnalytic

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable (D E : Dual L) (M : SBM L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)

variable {X : Type*} [Fintype X] (p : FiniteLaw X) (m : X → Law L)

theorem pair_difference (μ ν ξ η : Law L) :
    pair (gap μ ν) (gap ξ η) (entropyPair M) =
      (M.coupling μ ξ - M.coupling μ η) - (M.coupling ν ξ - M.coupling ν η) := by
  change gap μ ν (partialMap (gap ξ η) (entropyPair M)) = _
  let f := fun σ => (⟨M.probe σ,M.probe_cont σ⟩ : C(Msg L,ℝ))
  have he : partialMap (gap ξ η) (entropyPair M) = f ξ-f η := rfl
  rw [he,gap,sub_apply,map_sub,map_sub]
  rfl

theorem pair_self (μ ν : Law L) :
    pair (gap μ ν) (gap μ ν) (entropyPair M) =
      2*(M.H μ+M.H ν-M.coupling μ ν) := by
  rw [pair_difference,M.coupling_comm ν μ,M.H_coupling,M.H_coupling]; ring

theorem mean_pair :
    p.expect (fun i => pair (gap (m i) (pooled p m)) (gap (m i) (pooled p m)) (entropyPair M)) =
    2*(p.expect (fun i => M.H (m i))-M.H (pooled p m)) := by
  have he : p.expect (fun i => M.coupling (m i) (pooled p m)) = M.H (pooled p m)*2 := by
    rw [M.H_coupling,div_mul_cancel₀ _ two_ne_zero]
    exact (pooled_eval p m (M.probe_cont (pooled p m))).symm
  simp only [pair_self,expect_mul_left,expect_sub,expect_add,expect_const,he]
  ring

include hb hr in
theorem average_entropy (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hs : tailRate d b r < 1) :
    |p.expect (fun i => M.H (m i))-M.H (pooled p m)| ≤
    pairCost d b r/2 * dispersion p m hd b r := by
  have he (i) :
      |pair (gap (m i) (pooled p m)) (gap (m i) (pooled p m)) (entropyPair M)| ≤
        pairCost d b r*radius (gap (m i) (pooled p m)) hd b r ^ 2 := by
    rw [sq,← mul_assoc]; exact pair_bound _ _ M hd hb hr hw hs
  have hh := (abs_expect_sum p _).trans (expect_mono p he)
  rw [mean_pair,abs_mul,abs_of_pos two_pos,expect_mul_left] at hh
  unfold dispersion
  linarith only [hh]

theorem exponent_exists (hd : 0 < d) (hb : d ≤ b) :
    ∃ r : ℝ, 1 < r ∧ tailRate d b r < 1 := by
  have h : Continuous (tailRate d b) := by unfold tailRate;fun_prop
  have he : tailRate d b 1 < 1 := by
    rw [tailRate,one_pow,mul_one]
    exact sub_lt_self _ (div_pos hd (hd.trans_le hb))
  exact ((h.continuousWithinAt (x := 1) (s := Set.Ioi (1:ℝ))).eventually
    (gt_mem_nhds he) |>.and (eventually_mem_nhdsWithin (s := Set.Ioi (1:ℝ)))).exists.imp
      fun _ h => ⟨h.2,h.1⟩

end ReplicaMetric
end Visibility
