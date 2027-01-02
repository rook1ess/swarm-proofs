module
public import Visibility.MarkRecoil

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

theorem shift_cov_square {p q u v r s : ℝ}
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (r-p*q)^2 ≤ 2*(s-u*v)^2 + 6*((s-r)^2+(u-p)^2+(v-q)^2) := by
  have h₁ : (q*(u-p))^2 ≤ (u-p)^2 := by
    rw [mul_pow];exact mul_le_of_le_one_left (sq_nonneg _)
      (show _^2 ≤ (1:ℝ) by simpa using pow_le_pow_left₀ hq.1 hq.2 2)
  have h₂ : (u*(v-q))^2 ≤ (v-q)^2 := by
    rw [mul_pow];exact mul_le_of_le_one_left (sq_nonneg _)
      (show _^2 ≤ (1:ℝ) by simpa using pow_le_pow_left₀ hu.1 hu.2 2)
  have h₃ (a b c d : ℝ) :
      (a+b+c+d)^2 ≤ 2*a^2+6*(b^2+c^2+d^2) := by
    linarith only [sq_nonneg (a-b-c-d),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  have h₄ := h₃ (s-u*v) (r-s) (q*(u-p)) (u*(v-q))
  linarith only [h₁,h₂,h₄]

theorem unit_product {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x*y ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hx.1 hy.1,(mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul _)⟩

omit [DecidableEq L] [NeZero n] in
theorem unit_cov (Q : FiniteLaw (Labels n L)) {g h : Labels n L → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (hh : ∀ x, h x ∈ Set.Icc (0:ℝ) 1) :
    |Q.covariance g h| ≤ 1 := by
  have hv := Weighted.bounded_mean Q (fun x => unit_product (hg x) (hh x))
  have hu := unit_product (Weighted.bounded_mean Q hg) (Weighted.bounded_mean Q hh)
  unfold covariance
  exact abs_le.mpr ⟨by linarith [hu.2,hv.1],by linarith [hu.1,hv.2]⟩

omit [DecidableEq L] [NeZero n] in
theorem cov_change (Q : FiniteLaw (Labels n L)) {g h : Labels n L → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (hh : ∀ x, h x ∈ Set.Icc (0:ℝ) 1)
    (P : FiniteLaw (Labels (n+1) L)) :
    Q.covariance g h ^ 2 ≤
      2*P.covariance (g ∘ remaining) (h ∘ remaining) ^ 2 +
      6*(recoil Q (fun x => g x*h x) P ^ 2 + recoil Q g P ^ 2 + recoil Q h P ^ 2) :=
  shift_cov_square (Weighted.bounded_mean Q hh) (Weighted.bounded_mean P (fun x => hg (remaining x)))

end Side
end Visibility
