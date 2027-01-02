module
public import Visibility.PairAverage
public import Visibility.ResampleLabels

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
open Function Astra.Binary Perturb
variable {m : ℕ} {b K N : ℝ} {w z : Edge m → ℝ}

def weighted (z : Edge m → ℝ) (g : Graph m) := ∑ e, z e * bit (g e)

theorem weighted_osc (hz : ∀ e, z e ∈ Set.Icc (0:ℝ) 1) :
    Osc (weighted z) (fun _ => 1) := by
  intro g e x y
  unfold weighted
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single e]
  · rw [update_self,update_self]
    cases x <;> cases y <;> simp [bit,abs_of_nonneg (hz e).1,(hz e).2]
  · intro j _ h
    simp [update_of_ne h]
  · simp

theorem weighted_mean (z : Edge m → ℝ) (sm : Small (1/N) b)
    (hw : ∀ e, w e ∈ Set.Ioc (0:ℝ) b) :
    (trial w (1/N)).expect (weighted z) = 1/N * ∑ e, w e*z e := by
  unfold weighted
  rw [expect_fintype_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hv : 1/N*w e ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg sm.pos.le (hw e).1.le,(sm.bound (hw e).2).trans (by norm_num)⟩
  rw [expect_mul_left,trial,one (fun i => coin (1/N*w i)) e bit,coin_mean hv]
  simp only [bit,↓reduceIte,Bool.false_eq_true]
  ring

theorem weighted_error [NeZero m] (hK : 0 < K) (hN : N = K*m)
    (sm : Small (1/N) b) (hw : ∀ e, w e ∈ Set.Ioc (0:ℝ) b)
    (hz : ∀ e, z e ∈ Set.Icc (0:ℝ) 1) :
    (trial w (1/N)).expect (fun g =>
      |(2*N/(m:ℝ)^2)*weighted z g - (2/(m:ℝ)^2)*∑ e, w e*z e|) ≤
        2*Real.sqrt (K*b)/Real.sqrt m := by
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hb := sm.hpos
  have hv := (trial_variance sm hw (weighted_osc hz)).trans
    (mul_le_mul_of_nonneg_right (edge_count m) (by have := sm.pos; positivity))
  have h : (2*N/(m:ℝ)^2)^2 * (trial w (1/N)).covariance (weighted z) (weighted z) ≤
      (2*Real.sqrt (K*b)/Real.sqrt m)^2 := by
    apply (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq
    rw [div_pow (2*Real.sqrt (K*b)),mul_pow (2:ℝ) (Real.sqrt _),Real.sq_sqrt hm.le,
      Real.sq_sqrt (mul_pos hK hb).le,hN]
    field_simp
  have hh := scaled_fluctuation _ _ (by positivity) h
  rw [weighted_mean z sm hw,← mul_assoc,
    show 2*N/(m:ℝ)^2*(1/N) = 2/(m:ℝ)^2 by rw [hN]; field_simp] at hh
  exact hh

end RecoveryFit
end Visibility
