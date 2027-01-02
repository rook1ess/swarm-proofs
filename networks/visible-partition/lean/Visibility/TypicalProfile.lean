module
public import Visibility.RankFrequency

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] {M : Mother A} {n m : ℕ} {D : ℝ} {d : Profile n}

def tol (D : ℝ) := threshold (2*D^2)
def typical (M : Mother A) (D : ℝ) (n : ℕ) : Guard n := fun m d =>
  (∑ i, d i = 2*m) ∧ discrepancy M.parent d ≤ tol D*sqrt n

theorem tol_pos (D : ℝ) : 0 < tol D := threshold_pos (by positivity)

theorem Large.cap_pos (h : M.Large D n) : 0 < D := by
  obtain ⟨i⟩ := M.parent.inhabited
  exact (M.pos i).trans_le (h.bound i)

theorem Large.window (h : M.Large D n) (R : Hidden A) :
    Window (M.child R) (2*D^2) n := by
  refine ⟨h.pos,by positivity,h.cap,fun i j => ?_⟩
  have hm : M.w i.1*M.w j.1 ≤ D^2 := by
    rw [sq]
    exact mul_le_mul (h.bound _) (h.bound _) (M.pos _).le h.cap_pos.le
  have ht : -1 ≤ Quadrature.sign i.2 * Quadrature.sign j.2 := by
    nlinarith [sign_small i.2,sign_small j.2,sq_nonneg (Quadrature.sign i.2 + Quadrature.sign j.2)]
  have hh : signal R.a i.2 j.2 ≤ 2 := by
    unfold signal
    linarith only [mul_le_mul_of_nonneg_left ht R.range.1,R.range.2]
  rw [mul_comm 2]
  exact mul_le_mul hm hh (signal_pos R.range _ _).le (sq_nonneg _)

theorem typical_rare (h : M.Large D n) (R : Hidden A) :
    prob ((M.child R).law n 1) (fun g => ¬ accepted (M.typical D n) g) ≤ 1/8 := by
  simpa only [tol,accepted,typical,degree_sum,true_and,discrepancy_child]
    using (h.window R).profile_rare

theorem typical_count (ht : M.typical D n m d) :
    |2*m-n*M.mean^2| ≤ tol D*sqrt n := by
  have hh := discrepancy_le M.parent d zero_le_one (f := fun k => (k:ℝ))
    (fun k => by rw [abs_of_nonneg (Nat.cast_nonneg _),one_mul,quad];nlinarith)
  have hd : ∑ i, (d i:ℝ) = 2*(m:ℝ) := by exact_mod_cast ht.1
  rw [target_id,hd,one_mul] at hh
  exact hh.trans ht.2

theorem typical_location (h : M.Large D n) (ht : M.typical D n m d) :
    M.location d ≤ (D*tol D)^2 := by
  have hw (i : A) : |M.w i| ≤ D := (abs_of_pos (M.pos _)).trans_le (h.bound i)
  have hx (k : ℕ) : |(M.posterior k).expect M.w| ≤ D*quad k :=
    (abs_expect_le _ hw).trans (le_mul_of_one_le_right h.cap_pos.le
      (le_add_of_nonneg_left (sq_nonneg _)))
  have he := (discrepancy_le M.parent d h.cap_pos.le hx).trans
    (mul_le_mul_of_nonneg_left ht.2 h.cap_pos.le)
  rw [target_post M M.w hw,← mul_assoc] at he
  rw [location,cost,div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) h.pos)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,Real.sq_sqrt h.pos.le] at hh
  exact hh.trans (by linarith [mul_nonneg (sq_nonneg (D*tol D)) h.pos.le])

end Mother
end Visibility
