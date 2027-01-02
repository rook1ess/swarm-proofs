module
public import Visibility.Products

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Huber
open Real
variable {I X : Type*} [Fintype I] [Fintype X] {R A B D t h ε : ℝ}

def limit (R x : ℝ) := max (-R) (min R x)
def loss (R x : ℝ) := x^2 - (x-limit R x)^2

theorem limit_abs (hR : 0 ≤ R) (x : ℝ) : |limit R x| ≤ R :=
  abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩

theorem limit_normal (x : ℝ) {z : ℝ} (hz : |z| ≤ R) :
    (x-limit R x)*(z-limit R x) ≤ 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  unfold limit
  rcases le_total R x with hh|hh
  · rw [min_eq_left hh,max_eq_right (by linarith)]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  rw [min_eq_right hh]
  rcases le_total (-R) x with hk|hk
  · rw [max_eq_right hk,sub_self,zero_mul]
  rw [max_eq_left hk]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem limit_sq (hR : 0 ≤ R) (x : ℝ) : (limit R x)^2 ≤ loss R x := by
  unfold loss
  linarith [limit_normal x (show |(0:ℝ)| ≤ R by simpa using hR)]

theorem loss_add (hR : 0 ≤ R) (x y : ℝ) :
    loss R (x+y) ≤ loss R x + 2*(limit R x)*y + y^2 := by
  unfold loss
  linarith [limit_normal x (limit_abs hR (x+y)),sq_nonneg (limit R (x+y) - limit R x - y)]

theorem quadratic {x : ℝ} (h : |x| ≤ R) : loss R x = x^2 := by
  simp [loss,limit,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

def normSq (x : I → ℝ) := ∑ i, (x i)^2
def cost (R : ℝ) (x : I → ℝ) := ∑ i, loss R (x i)
def clip (R : ℝ) (x : I → ℝ) := fun i => limit R (x i)
def dot (x y : I → ℝ) := ∑ i, x i*y i

theorem clip_sq (hR : 0 ≤ R) (x : I → ℝ) : normSq (clip R x) ≤ cost R x :=
  Finset.sum_le_sum fun _ _ => limit_sq hR _

theorem cost_nonneg (hR : 0 ≤ R) (x : I → ℝ) : 0 ≤ cost R x :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (clip_sq hR x)

theorem cost_add (hR : 0 ≤ R) (x y : I → ℝ) :
    cost R (x+y) ≤ cost R x + 2*dot (clip R x) y + normSq y := by
  simp only [cost,Pi.add_apply,dot,clip,normSq,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [← mul_assoc]; exact loss_add hR _ _

theorem cost_eq {x : I → ℝ} (h : ∀ i, |x i| ≤ R) : cost R x = normSq x :=
  Finset.sum_congr rfl fun i _ => quadratic (h i)

theorem cost_zero (hR : 0 ≤ R) : cost R (0 : I → ℝ) = 0 := by
  rw [cost_eq (fun _ => by simpa using hR)]
  simp [normSq]

end Huber
end Visibility
