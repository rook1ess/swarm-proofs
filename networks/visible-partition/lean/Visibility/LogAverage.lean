module
public import Visibility.Model

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
open Real
variable {X : Type*} [Fintype X] (P : FiniteLaw X) (A : X → Prop) (ha : 0 < prob P A)

def eventLaw (ha : 0 < prob P A) : FiniteLaw X where
  weight x := P.weight x * hit A x / prob P A
  nonneg x := div_nonneg (mul_nonneg (P.nonneg x) (hit_mem _ _).1) ha.le
  total := by rw [← Finset.sum_div]; exact div_self ha.ne'

theorem event_mean (f : X → ℝ) :
    (eventLaw P A ha).expect f = P.expect (fun x => hit A x * f x) / prob P A := by
  simp only [expect,eventLaw,div_mul_eq_mul_div,mul_assoc,Finset.sum_div]

theorem event_cost (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    prob P A * (eventLaw P A ha).expect f ≤ P.expect f := by
  rw [event_mean,mul_div_cancel₀ _ ha.ne']
  exact expect_mono _ fun x => mul_le_of_le_one_left (hf x) (hit_mem _ _).2

theorem mean_log (f : X → ℝ) (hf : ∀ x, 0 < f x) :
    P.expect (fun x => log (f x)) ≤ log (P.expect f) := by
  have hp := P.expect_pos hf
  have h := P.expect_mono fun x => log_le_sub_one_of_pos (div_pos (hf x) hp)
  simp only [log_div (hf _).ne' hp.ne',expect_sub,expect_const,expect_div,div_self hp.ne'] at h
  linarith

theorem mean_exp (f : X → ℝ) :
    exp (P.expect f) ≤ P.expect (fun x => exp (f x)) := by
  have h := mean_log P (fun x => exp (f x)) (fun _ => exp_pos _)
  simp only [log_exp] at h
  exact (exp_le_exp.mpr h).trans_eq (exp_log (P.expect_pos fun _ => exp_pos _))

def blend (u x : ℝ) := 1 + u*(x-1)

theorem blend_pos {u x : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hx : 0 < x) :
    0 < blend u x := by
  unfold blend
  rcases le_total 1 x with h|h
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu.1 (sub_nonneg.mpr h))
  · nlinarith [hu.2]

theorem blend_mean (u : ℝ) (f : X → ℝ) :
    P.expect (fun x => blend u (f x)) = blend u (P.expect f) := by
  simp only [blend,expect_add,expect_const,expect_mul_left,expect_sub]

theorem inv_blend_bound {u x : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hx : 0 < x) :
    1 / blend u x ≤ 1 - u*(x-1) + u^2*(x^2 + 1/x) := by
  have hb := blend_pos hu hx
  rw [div_le_iff₀ hb]
  have h : (x-1)^2 ≤ (x^2 + 1/x)*blend u x := by
    rcases le_total 1 x with h|h
    · have he : 1 ≤ blend u x := le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.mpr h))
      exact (show (x-1)^2 ≤ x^2 + 1/x by nlinarith [one_div_pos.mpr hx]).trans
        (le_mul_of_one_le_right (by positivity) he)
    · have he : x ≤ blend u x := by unfold blend; nlinarith [hu.2]
      exact (show (x-1)^2 ≤ 1 by nlinarith).trans (le_trans (div_mul_cancel₀ 1 hx.ne').symm.le
        (mul_le_mul (le_add_of_nonneg_left (sq_nonneg _)) he hx.le (by positivity)))
  have he := mul_le_mul_of_nonneg_left h (sq_nonneg u)
  unfold blend at *
  linarith

theorem inv_blend_mean {u C : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    {f : X → ℝ} (hf : ∀ x, 0 < f x) (hm : P.expect f = 1)
    (hc : P.expect (fun x => f x^2) + P.expect (fun x => 1/f x) ≤ C) :
    P.expect (fun x => 1 / blend u (f x)) ≤ exp (C*u^2) := by
  apply (P.expect_mono (fun x => inv_blend_bound hu (hf x))).trans
  simp only [expect_add,expect_sub,expect_const,expect_mul_left,hm,sub_self,mul_zero,sub_zero]
  linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg u),add_one_le_exp (C*u^2)]

end NoiseFloor
end Visibility
