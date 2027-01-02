module
public import Visibility.TypicalProfile

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] {M : Mother A} {n m : ℕ} {D : ℝ} {d : Profile n}

def edgeCap (M : Mother A) (D : ℝ) := M.mean^2+tol D
def biasCap (D : ℝ) := (D*tol D)^2

def ample (M : Mother A) (D : ℝ) (n : ℕ) := 2*tol D*sqrt n ≤ n*M.mean^2

theorem ample_large (M : Mother A) (D : ℝ) : ∀ᶠ n in atTop, M.ample D n := by
  have hu := M.mean_pos
  filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2*tol D/M.mean^2))] with n hn
  have ht : 2*tol D ≤ sqrt n*M.mean^2 := (div_le_iff₀ (by positivity)).mp hn
  unfold ample
  exact (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _)).trans_eq (by
    rw [mul_right_comm,← sq,sq_sqrt (Nat.cast_nonneg n)])

theorem large_eventually (M : Mother A) {D : ℝ} (hw : ∀ i, M.w i ≤ D) :
    ∀ᶠ n in atTop, M.Large D n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*D^2)),
    eventually_gt_atTop (0:ℕ)] with n hn hp
  exact ⟨by exact_mod_cast hp,hn,hw⟩

theorem count_low (ha : M.ample D n) (ht : M.typical D n m d) :
    n*M.mean^2/2 ≤ 2*(m:ℝ) := by
  unfold ample at ha
  linarith [(abs_le.mp (typical_count ht)).1]

theorem count_high (h : M.Large D n) (ht : M.typical D n m d) :
    (m:ℝ) ≤ M.edgeCap D*n := by
  have hs : sqrt n ≤ n := by
    have hh := mul_le_mul_of_nonneg_left (sqrt_ge h.pos) (sqrt_nonneg (n:ℝ))
    rwa [mul_one,← sq,sq_sqrt h.pos.le] at hh
  unfold edgeCap
  linarith only [(abs_le.mp (typical_count ht)).2,
    mul_le_mul_of_nonneg_left hs (tol_pos D).le,show 0 ≤ (m:ℝ) by positivity]

theorem valid_typical (h : M.Large D n) (ha : M.ample D n) :
    M.Valid (biasCap D) (M.edgeCap D) (M.typical D n) := by
  intro m d ht
  refine ⟨?_,count_high h ht,typical_location h ht⟩
  have hp := M.mean_pos
  have hn := h.pos
  have he : 0 < 2*(m:ℝ) := lt_of_lt_of_le (by positivity) (count_low ha ht)
  exact Nat.cast_pos.mp (by linarith : 0 < (m:ℝ))

def density (M : Mother A) (D : ℝ) (R : Hidden A) (n : ℕ) :=
  M.testWeight D (biasCap D) (M.edgeCap D) (M.typical D n) R

theorem power (h : M.Large D n) (ha : M.ample D n) (R : Hidden A) (E : Graph n → Prop) :
    prob ((M.child R).law n 1) E ≤
      NoFinest.dot (M.parent.law n 1) (M.density D R n) (hit E) + 1/4 :=
  guarded_power h (valid_typical h ha) R (typical_rare h R) E

end Mother
end Visibility
