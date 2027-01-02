module
public import Visibility.ProbeReplacement

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

omit [DecidableEq L] [Nonempty L] in
theorem empty_information (P : FiniteLaw L) : (Side.empty L).info P = 0 := by
  have he : P.output (Side.empty L).kernel = (Side.empty L).base :=
    weights_ext fun y => P.expect_const _
  rw [Side.info,Pin.price,he,KL]
  simp only [div_self ((Side.empty L).full _).ne',log_one,expect_const]

theorem boosted_test :
    costTest H = (4:ℝ) • (costTest (boost H)-costTest (boost (Side.empty L))) := by
  ext u
  let Q : FiniteLaw L := ⟨u.val,u.property.1,u.property.2⟩
  rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul]
  change H.cost u = 4*((boost H).cost u - (boost (Side.empty L)).cost u)
  rw [← H.coord_info,← (boost H).coord_info,← (boost (Side.empty L)).coord_info]
  change H.info Q = 4*((boost H).info Q-(boost (Side.empty L)).info Q)
  simp only [boost,fair_info,empty_information]
  ring

def markVariance (H : Side L Z) (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :=
  signalVariance (M.iid n) (baseData M W sm hu) (site H n)

omit [Nonempty L] in
theorem mark_deviation (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) :
    gap (emp Q) (averageLaw M W t n) (costTest H) =
      (site H n).info Q - fieldMean (M.iid n) (baseData M W sm hu) (site H n) := by
  change H.average (emp Q)- H.average (averageLaw M W t n) = _
  rw [site_info,← score_zero M W H sm hu,MarkFlow.score,observed_zero,fieldMean]
  exact congrArg (fun c => H.average (emp Q) - c)
    ((Side.Iso.comm (W.column n) (M.network sm hu)).condition_eq _ _)

omit [Nonempty L] in
theorem mark_variance_eq (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    W.fullEval M (n := n) t
      (fun Q => gap (emp Q) (averageLaw M W t n) (costTest H) ^ 2) = markVariance M W H sm hu := by
  rw [W.full_append M sm hu,(Side.Iso.comm _ _).condition_eq]
  simp_rw [mark_deviation M W H sm hu]
  rfl

theorem boost_bound (D : Dual L) :
    (D (costTest H))^2 ≤ 32*((D (costTest (boost H)))^2+
      (D (costTest (boost (Side.empty L))))^2) := by
  rw [boosted_test H,map_smul,smul_eq_mul,map_sub]
  linarith only [sq_nonneg (D (costTest (boost H))+D (costTest (boost (Side.empty L))))]

theorem mark_variance_bound (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    markVariance M W H sm hu ≤ 32*(markVariance M W (boost H) sm hu +
      markVariance M W (boost (Side.empty L)) sm hu) := by
  rw [← mark_variance_eq,← mark_variance_eq,← mark_variance_eq,← W.full_add,← W.full_mul]
  exact W.full_mono M t (fun _ => boost_bound _ _)

end ReplicaMetric
end Visibility
