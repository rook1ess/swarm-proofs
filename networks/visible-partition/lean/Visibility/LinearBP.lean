module
public import Visibility.MomentRadius

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable {t : ℝ} {Y : Type*} [Fintype Y] (M : SBM L) (W : Side L Y)

theorem value_add (ht : 0 ≤ t) (μ : Law L) (f l : C(Msg L,ℝ)) :
    M.bpValue t μ (f+l) = M.bpValue t μ f + M.bpValue t μ l := by
  apply (M.bpValue_sum ht μ (f+l)).unique
  convert (M.bpValue_sum ht μ f).add (M.bpValue_sum ht μ l) using 1
  funext j
  have h (v : Children L j) : M.test t (f+l : C(Msg L,ℝ)) v =
      M.test t f v + M.test t l v := mul_add _ _ _
  simp only [h,integral_add (compact_int (M.test_cont t f.continuous))
    (compact_int (M.test_cont t l.continuous)),mul_add]

theorem value_scale (ht : 0 ≤ t) (μ : Law L) (c : ℝ) (f : C(Msg L,ℝ)) :
    M.bpValue t μ (c • f) = c*M.bpValue t μ f := by
  apply (M.bpValue_sum ht μ (c • f)).unique
  convert (M.bpValue_sum ht μ f).mul_left c using 1
  funext j
  have h (v : Children L j) : M.test t (c • f : C(Msg L,ℝ)) v = c*M.test t f v :=
    mul_left_comm _ _ _
  simp only [h,integral_const_mul,mul_left_comm (pois t j) c]

theorem kernel_add (f l : C(Msg L,ℝ)) :
    W.kernelTest (f+l) = W.kernelTest f+W.kernelTest l := by
  ext u
  simp only [Side.kernelTest,ContinuousMap.coe_mk,Side.test,ContinuousMap.add_apply,mul_add,
    Finset.sum_add_distrib]

theorem kernel_scale (c : ℝ) (f : C(Msg L,ℝ)) :
    W.kernelTest (c • f) = c • W.kernelTest f := by
  ext u
  simp only [Side.kernelTest,ContinuousMap.coe_mk,Side.test,ContinuousMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_left_comm _ c]

def errorLin (ht : 0 ≤ t) (μ : Law L) : C(Msg L,ℝ) →ₗ[ℝ] ℝ where
  toFun f := W.discrepancy M t f μ
  map_add' f l := by
    unfold Side.discrepancy Side.prediction Visibility.Star.eval
    rw [kernel_add,value_add M ht]
    simp only [ContinuousMap.add_apply,integral_add (compact_int f.continuous)
      (compact_int l.continuous)]
    ring
  map_smul' c f := by
    unfold Side.discrepancy Side.prediction Visibility.Star.eval
    rw [kernel_scale,value_scale M ht]
    simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,RingHom.id_apply,mul_sub]

theorem error_norm (ht : 0 ≤ t) (hu : ∀ a i, M.kernel a i ≤ b)
    (μ : Law L) (f : C(Msg L,ℝ)) :
    ‖errorLin M W ht μ f‖ ≤ (1+exp (t*b))*‖f‖ := by
  rw [Real.norm_eq_abs,add_mul,one_mul]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ ((M.bpSize ht hu μ (W.kernelTest f)).trans
    (mul_le_mul_of_nonneg_left (W.test_norm f) (exp_pos _).le))
  unfold Visibility.Star.eval
  simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
      (f := fun u => f u) (Eventually.of_forall (fun u => f.norm_coe_le_norm u))

def errorMap (ht : 0 ≤ t) (μ : Law L) : Dual L :=
  (errorLin M W ht μ).mkContinuous _ (error_norm M W ht (Classical.choose_spec M.bound).2 μ)

theorem error_eval (ht : 0 ≤ t) (μ : Law L) (f : C(Msg L,ℝ)) :
    errorMap M W ht μ f = W.discrepancy M t f μ := rfl

end ReplicaMetric
end Visibility
