module
public import Visibility.EdgePoincare
public import Visibility.DriftSquare
public import Visibility.RatioVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Dissipation
open NoiseFloor Function Real Astra.Binary
variable {n : ℕ} {p : Edge n → FiniteLaw Bool} {R : Fin n → Graph n → ℝ} {C : ℝ}

variable {I : Type*} [Fintype I] [DecidableEq I] {k t : ℝ}

def multiplier (k : ℝ) := k*Drift.coef k

theorem multiplier_pos (hk : 1 ≤ k) : 0 < multiplier k := by
  have := zero_lt_one.trans_le hk
  unfold multiplier Drift.coef; positivity

theorem step_log {u v q : ℝ} (hk : 1 ≤ k) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (h₁ : u/v ≤ k) (h₂ : (u/v)⁻¹ ≤ k) :
    q*u*(log u-log v)^2 ≤ multiplier k * (q*remainder Λ Real.log u v) := by
  rw [Λ_remainder hu hv,← log_div hu.ne' hv.ne']
  have hi := div_pos hu hv
  have h₀ := zero_lt_one.trans_le hk
  calc
    _ = q*v*((u/v)*log (u/v)^2) := by field_simp
    _ ≤ q*v*(k*(Drift.coef k*Λ (u/v))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h₁ (Drift.log_cost hk hi h₁ h₂) (sq_nonneg _) h₀.le) (mul_pos hq hv).le
    _ = _ := by unfold multiplier;ring

def boundedRatio (P Q : FiniteLaw (Obs I)) (k : ℝ) :=
  ∀ g i, g i = false →
    (P.weight (toggle i g)/Q.weight (toggle i g)) / (P.weight g / Q.weight g) ≤ k

theorem gradient_bound {P Q : FiniteLaw (Obs I)}
    (hp : ∀ g, 0 < P.weight g) (hq : ∀ g, 0 < Q.weight g)
    (hk : 1 ≤ k) (ht : 0 < t) (hPQ : boundedRatio P Q k) (hQP : boundedRatio Q P k) :
    P.expect (Dissipation.gradient (logRatio P Q)) ≤
    multiplier k * t * dissipation Λ Real.log Q.weight P.weight t := by
  rw [gradient_sum,dissipation,mul_assoc,mul_div_cancel₀ _ ht.ne',
    Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  cases hg : g i
  case true => simp
  simp only [Bool.false_eq_true,↓reduceIte,logRatio]
  have hv := hQP g i hg
  have hz : ((P.weight (toggle i g)/Q.weight (toggle i g)) / (P.weight g/Q.weight g))⁻¹ ≤ k := by
    rw [show ∀ a b c d : ℝ, ((a/b)/(c/d))⁻¹ = (b/a)/(d/c) by
      intro a b c d; simp only [div_eq_mul_inv,mul_inv,inv_inv];ring]
    exact hv
  have he := step_log hk (div_pos (hp (toggle i g)) (hq (toggle i g))) (div_pos (hp g) (hq g))
    (hq (toggle i g)) (hPQ g i hg) hz
  rwa [mul_div_cancel₀ _ (hq _).ne'] at he

theorem nonneg {P Q : FiniteLaw (Obs I)}
    (hp : ∀ g, 0 < P.weight g) (hq : ∀ g, 0 < Q.weight g) (ht : 0 < t) :
    0 ≤ dissipation Λ Real.log Q.weight P.weight t := by
  apply div_nonneg _ ht.le
  refine Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun i _ => ?_
  split
  · exact le_rfl
  have hu := div_pos (hp (toggle i g)) (hq (toggle i g))
  have hv := div_pos (hp g) (hq g)
  rw [Λ_remainder hu hv]
  exact mul_nonneg (hq _).le (mul_nonneg hv.le (Λ_nonneg (div_pos hu hv)))

end Dissipation
end Visibility
