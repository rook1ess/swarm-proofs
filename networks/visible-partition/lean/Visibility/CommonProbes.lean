module
public import Visibility.SharedCurvature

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

variable {I : Type*} [Fintype I] (R : I → Side L Bool)

def silent (L : Type*) : Side L Bool where
  kernel _ := uniform Bool
  base := uniform Bool
  positive _ _ := by simp [uniform]
  full _ := by simp [uniform]

def family : Option I → Side L Bool
  | .none => silent L
  | .some i => R i

def simultaneous := allMarks (family R)

omit [Nonempty L] [DecidableEq L] in
theorem silent_site (P : FiniteLaw (Labels n L)) :
    (site (silent L) n).info P = 0 ∧ (site (Side.empty L) n).info P = 0 := by
  have he : P.output (site (silent L) n).kernel = (site (silent L) n).base :=
    weights_ext fun y => P.expect_const ((MarkFlow.site (silent L) n).base.weight y)
  have hv : P.output (site (Side.empty L) n).kernel = (site (Side.empty L) n).base :=
    weights_ext fun y => P.expect_const ((MarkFlow.site (Side.empty L) n).base.weight y)
  constructor
  · rw [Side.info,Pin.price,he,KL]
    simp only [div_self ((MarkFlow.site (silent L) n).full _).ne',log_one,expect_const]
  · rw [Side.info,Pin.price,hv,KL]
    simp only [div_self ((MarkFlow.site (Side.empty L) n).full _).ne',log_one,expect_const]

theorem same_boost :
    (site (boost (silent L)) n).info = (site (boost (Side.empty L)) n).info := by
  funext P
  rw [boost_value,boost_value,(silent_site _).1,(silent_site _).2]

theorem neutral_variance (P : FiniteLaw (Labels n L)) (A : Side (Labels n L) Y) :
    signalVariance P A (site (boost (silent L)) n) =
      signalVariance P A (site (boost (Side.empty L)) n) := by
  rw [signalVariance,signalVariance,fieldMean,fieldMean,probeRisk,probeRisk,same_boost]

theorem total_variance_bound (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    probeSum M W R sm hu ≤
      (1+(Fintype.card I:ℝ)) * ∑ i, markVariance M W (boost (family R i)) sm hu := by
  rw [Fintype.sum_option,probeSum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  let F := fun i => markVariance M W (boost (R i)) sm hu
  let E := markVariance M W (boost (Side.empty L)) sm hu
  have he : markVariance M W (boost (family R none)) sm hu = E :=
    neutral_variance (M.iid n) (baseData M W sm hu)
  rw [he]
  have hv : 0 ≤ ∑ i, F i :=
    Finset.sum_nonneg fun i _ => expect_nonneg _ fun _ => sq_nonneg _
  have hp : 0 ≤ E := expect_nonneg _ fun _ => sq_nonneg _
  change (∑ i, F i)+ _ * E ≤ (1+_)*(E+∑ i, F i)
  linarith only [hp,mul_nonneg (Nat.cast_nonneg (Fintype.card I) (α := ℝ)) hv]

end ReplicaMetric
end Visibility
