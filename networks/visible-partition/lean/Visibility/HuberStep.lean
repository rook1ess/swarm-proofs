module
public import Visibility.LocalGaussian

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Huber
open Real
variable {I X : Type*} [Fintype I] [Fintype X] {R A B D t h ε : ℝ}

variable {P : FiniteLaw X} {F : X → I → ℝ}

def direction (R t : ℝ) (z : I → ℝ) := fun i => limit R (z i) / t

theorem direction_dot (R t : ℝ) (z y : I → ℝ) :
    dot (direction R t z) y = dot (clip R z) y / t := by
  simp only [dot,direction,clip,div_mul_eq_mul_div,Finset.sum_div]

theorem direction_sq (hR : 0 ≤ R) (t : ℝ) (z : I → ℝ) :
    normSq (direction R t z) ≤ cost R z / t^2 := by
  have he : normSq (direction R t z) = normSq (clip R z) / t^2 := by
    simp only [normSq,direction,clip,div_pow,Finset.sum_div]
  rw [he]; exact div_le_div_of_nonneg_right (clip_sq hR z) (sq_nonneg _)

theorem local_direction (ht : 0 < t) (hR : 0 ≤ R) (hD : R*D ≤ t*ε)
    (z y : I → ℝ) (hy : (∑ i, |y i|) ≤ D) :
    |dot (direction R t z) y| ≤ ε := by
  rw [direction_dot,abs_div,abs_of_pos ht,div_le_iff₀ ht,mul_comm ε]
  apply le_trans _ hD
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hy hR)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (limit_abs hR _) (abs_nonneg _)

theorem step_cost (hR : 0 ≤ R) (hB : 1 < B) (ht : B < t) (z : I → ℝ) :
    cost R z/(2*t) + B*normSq (direction R t z)/2 ≤ cost R z/(2*(t-B)) := by
  have hb := zero_lt_one.trans hB
  have hp := hb.trans ht
  have hn := sub_pos.mpr ht
  refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (direction_sq hR t z) hb.le) two_pos.le)) ?_
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg B) (cost_nonneg hR z)]

theorem step (hf : Features P F) (hB : 1 < B) (ht : B < t) (hR : 0 ≤ R)
    (h : R*D ≤ t*min 1 (B-1)) (hd : ∀ x, (∑ i, |F x i|) ≤ D ∧ normSq (F x) ≤ D) (z : I → ℝ) :
    P.expect (fun x => exp (cost R (z+F x)/(2*t))) ≤
      exp (cost R z/(2*(t-B)) + D/(2*t)) := by
  have hp := zero_lt_one.trans (hB.trans ht)
  have hx (x) : exp (cost R (z+F x)/(2*t)) ≤
      exp (cost R z/(2*t) + D/(2*t)) * exp (dot (direction R t z) (F x)) := by
    rw [← exp_add,exp_le_exp,direction_dot]
    exact (div_le_div_of_nonneg_right
      ((cost_add hR z (F x)).trans (add_le_add le_rfl (hd x).2)) (by positivity : 0 ≤ 2*t)).trans_eq
      (by field_simp;ring)
  apply (expect_mono _ hx).trans
  rw [expect_mul_left]
  apply (mul_le_mul_of_nonneg_left (hf.mgf hB
    (fun x => local_direction hp hR h z (F x) (hd x).1)) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [step_cost hR hB ht z]

end Huber
end Visibility
