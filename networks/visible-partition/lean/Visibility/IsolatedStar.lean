module
public import Visibility.MarkedMotion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

def nilList (n : ℕ) : Fin 0 → Fin n := Fin.elim0

def nullStar (t : ℝ) (a : L) := M.prior.weight a * exp (-t*(M.degree a-1))

def isolationLoss (t : ℝ) (a : L) (x : Labels n L) :=
  (M.listWeight t a x (nilList n)-nullStar M t a)^2

def isolationCost (t : ℝ) (Q : FiniteLaw (Labels n L)) :=
  ∑ a, Q.expect (isolationLoss M t a)

theorem isolated_square (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a : L) (x : Labels n L) :
    isolationLoss M t a x ≤
      4*(M.prior.weight a*exp t)^2*(listScale t b/n+t^2*M.labelErr a x ^ 2) := by
  classical
  have h (z : Fin 0 → Fin n) :
      M.listWeight t a x z = M.listWeight t a x (nilList n) :=
    congrArg (M.listWeight t a x) (Subsingleton.elim _ _)
  have hg (z : Fin 0 → Fin n) : M.bareWeight t a x z = nullStar M t a := by
    simp [bareWeight,nullStar]
  have he := M.point_square sm hu a 0 x
  simp only [h,hg,expect_const,pow_zero,mul_one] at he
  exact he

omit [NeZero n] in
theorem null_star (Q : FiniteLaw (Labels n L)) (a : L) :
    M.star t a (kids Q (nilList n)) = nullStar M t a := by simp [SBM.star,nullStar]

omit [DecidableEq L] [NeZero n] in
theorem listed_loss (t : ℝ) (Q : FiniteLaw (Labels n L)) (a : L) :
    (M.listed t a Q (nilList n)-nullStar M t a)^2 ≤ Q.expect (isolationLoss M t a) := by
  unfold listed isolationLoss
  simpa only [expect_sub,expect_const] using Q.sq_expect_le_expect_sq
    (fun x => M.listWeight t a x (nilList n)-nullStar M t a)

omit [DecidableEq L] [NeZero n] in
theorem influence_loss (t : ℝ) (Q : FiniteLaw (Labels n L)) (a : L)
    {g : Labels n L → ℝ} (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    influence M t a Q (nilList n) g ^ 2 ≤ Q.expect (isolationLoss M t a) := by
  have he : influence M t a Q (nilList n) g = Q.expect fun x =>
      (g x-Q.expect g) * (M.listWeight t a x (nilList n)-nullStar M t a) := by
    simp only [influence,mul_sub,expect_sub,expect_mul_right,expect_const,
      sub_self,zero_mul,sub_zero]
  rw [he]
  apply (Q.sq_expect_le_expect_sq _).trans
  apply expect_mono
  intro x
  rw [mul_pow]
  have hh := Weighted.bounded_mean Q hg
  have hd : |g x-Q.expect g| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hh.2,(hg x).1],by linarith [hh.1,(hg x).2]⟩
  exact mul_le_of_le_one_left (sq_nonneg _)
    (by simpa using sq_le_sq.mpr (hd.trans (le_abs_self (1:ℝ))))

omit [NeZero n] in
theorem isolated_risk (sm : Small (t/n) b) (ht : 0 ≤ t) (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a)
    (Q : FiniteLaw (Labels n L)) {g : Labels n L → ℝ} (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    ρ*exp (-(t*b)) * (M.listMass t Q (nilList n) *
      W.markRisk Q g (M.after t Q (neighbors (nilList n)))) ≤ 3*isolationCost M t Q := by
  have h := W.mark_risk M sm ht hd hp hw hρ Q (nilList n) hg
  rw [pow_zero,mul_one] at h
  apply h.trans
  rw [isolationCost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [starCost,null_star]
  linarith only [influence_loss M t Q a hg,listed_loss M t Q a]

end Side
end Visibility
