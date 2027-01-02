module
public import Visibility.BiasedChild
public import Visibility.MixedDraws

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable {t : ℝ} {Y : Type*} [Fintype Y] (M : SBM L) (W : Side L Y)

def expectation (μ : Law L) : C(Msg L,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ u, f u ∂μ.toMeasure
  map_add' f l := integral_add (compact_int f.continuous) (compact_int l.continuous)
  map_smul' c f := integral_const_mul c (fun u => f u)

def action (μ : Law L) : Dual L :=
  (expectation μ).mkContinuous 1 fun f => by
    change ‖∫ u, f u ∂μ.toMeasure‖ ≤ 1*‖f‖
    simpa only [probReal_univ,mul_one,one_mul] using
      norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
        (f := fun u => f u) (Eventually.of_forall (fun u => f.norm_coe_le_norm u))

def gap (μ ν : Law L) : Dual L := action μ-action ν

def update (ht : 0 ≤ t) (μ : Law L) : Dual L := action μ - errorMap M W ht μ

def response (ht : 0 ≤ t) (μ ν : Law L) : Dual L := update M W ht μ-update M W ht ν

theorem gap_eval (μ ν : Law L) (f : C(Msg L,ℝ)) :
    gap μ ν f = (∫ u, f u ∂μ.toMeasure) - ∫ u, f u ∂ν.toMeasure := rfl

theorem update_eval (ht : 0 ≤ t) (μ : Law L) (f : C(Msg L,ℝ)) :
    update M W ht μ f = M.bpValue t μ (W.kernelTest f) := by
  change Visibility.Star.eval f μ - W.discrepancy M t f μ = _
  rw [Side.discrepancy,sub_sub_cancel]
  rfl

theorem response_eval (ht : 0 ≤ t) (μ ν : Law L) (f : C(Msg L,ℝ)) :
    response M W ht μ ν f =
      M.bpValue t μ (W.kernelTest f) - M.bpValue t ν (W.kernelTest f) := by
  rw [response,sub_apply,update_eval,update_eval]

theorem joint_test (t : ℝ) (f : C(Msg L,ℝ)) (v : Children L k) :
    M.test t (W.kernelTest f) v =
      W.base.expect (fun y => W.factor M t v y*f (W.message M t v y)) := by
  rw [SBM.test,Side.kernelTest,ContinuousMap.coe_mk,Side.test,Finset.mul_sum,expect]
  apply Finset.sum_congr rfl
  intro y _
  rw [Side.factor,Side.ratio,Side.message]
  have he := W.full y
  field_simp

end ReplicaMetric
end Visibility
