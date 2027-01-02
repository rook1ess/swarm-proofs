module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Scalar estimates in the finite-network comparison, §6.  The variables are
real numbers. The comparison point, its curvature and the message estimates
are separate hypotheses. We write X = u^4 and take a common multiplier v.
-/

@[expose] public section
noncomputable section
namespace Visibility.Contact

/-- First-order absorption with B₀ = R + 1. Here a = A ε, δ is the
Hamiltonian difference, and U is the upper bound C X². -/
theorem first_order {R a J θ δ h U : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hJ : 0 ≤ J) (hθ : 0 ≤ θ) (hd : -(R * θ) ≤ δ) (hh : h ^ 2 ≤ a)
    (hb : a + J + (R + 1) * θ + δ ≤ U) :
    a + J + θ + |δ| + h ^ 2 ≤ (R + 2) * U := by
  have hsum : a + J + θ ≤ U := by linarith only [hd, hb]
  have hθU : θ ≤ U := by linarith only [ha, hJ, hsum]
  have haU : a ≤ U := by linarith only [hJ, hθ, hsum]
  have hr := mul_le_mul_of_nonneg_left hθU hR
  rcases le_total 0 δ with hδ|hδ
  · rw [abs_of_nonneg hδ]
    linarith only [hb, hh, haU, mul_nonneg hR hθ, mul_nonneg hR (ha.trans haU)]
  · rw [abs_of_nonpos hδ]
    linarith only [hsum, hr, hd, hh, haU]

/-- Compare real numbers by squaring, with no sign condition on the left. -/
theorem of_squares {x y : ℝ} (hy : 0 ≤ y) (hp : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  apply le_of_not_gt
  intro h
  have hh := mul_pos (sub_pos.mpr h) (show 0 < x + y by linarith)
  linarith only [hh, hp]

variable {e h u v D C : ℝ}

/-- The square-root term uses the second summand of the smoothing penalty. -/
theorem sqrt_term (he : 0 ≤ e) (hh : 0 < h) (hu : 0 < u) (hv : 0 ≤ v)
    (hD : 1 ≤ D) (ha : v * e ≤ D * u ^ 8)
    (hb : (v * e) ^ 2 ≤ D * h * u ^ 12) :
    v * e * Real.sqrt (1 + u ^ 4 / h) ≤ 2 * D * u ^ 8 := by
  have hD0 : 0 ≤ D := by linarith
  have hbase := pow_le_pow_left₀ (mul_nonneg hv he) ha 2
  have hfrac : (v * e) ^ 2 * u ^ 4 / h ≤ D * u ^ 16 := by
    apply (div_le_iff₀ hh).2
    calc
      _ ≤ D * h * u ^ 12 * u ^ 4 := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = D * u ^ 16 * h := by ring
  have hcmp : D * u ^ 16 ≤ (D * u ^ 8) ^ 2 := by
    calc
      _ ≤ D * (D * u ^ 16) := le_mul_of_one_le_left (by positivity) hD
      _ = _ := by ring
  apply of_squares (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one, ← mul_div_assoc]
  linarith only [hbase, hfrac, hcmp, sq_nonneg (D * u ^ 8)]

/-- The first penalty summand and the cost A ε control the single pole. -/
theorem single_pole (he : 0 ≤ e) (hh : 0 < h) (hu : 0 < u) (hu' : u ≤ 1)
    (hv : 1 ≤ v) (hD : 0 ≤ D) (ha : v * e ≤ D * u ^ 8)
    (hb : v * e ≤ D * h * u ^ 3) :
    v * (e ^ 2 / (u * h)) ≤ D ^ 2 * u ^ 8 := by
  have h0 : e ≤ v * e := le_mul_of_one_le_left he hv
  have hu2 : u ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hu.le hu' 2
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos hu hh)).2
  calc
    v * e ^ 2 = (v * e) * e := by ring
    _ ≤ (D * u ^ 8) * (D * h * u ^ 3) :=
      mul_le_mul ha (h0.trans hb) he (by positivity)
    _ = D ^ 2 * u ^ 8 * (u * h) * u ^ 2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hu2

/-- Two copies of the first penalty bound control the double pole. -/
theorem double_pole (he : 0 ≤ e) (hh : 0 < h) (hu : 0 < u) (hu' : u ≤ 1)
    (hv : 1 ≤ v) (hD : 0 ≤ D) (hb : v * e ≤ D * h * u ^ 3) :
    v * (e ^ 2 * u ^ 3 / h ^ 2) ≤ D ^ 2 * u ^ 8 := by
  have h0 : e ≤ v * e := le_mul_of_one_le_left he hv
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (show 0 < h ^ 2 by positivity)).2
  calc
    v * (e ^ 2 * u ^ 3) = ((v * e) * e) * u ^ 3 := by ring
    _ ≤ ((D * h * u ^ 3) * (D * h * u ^ 3)) * u ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hb (h0.trans hb) he (by positivity))
        (by positivity)
    _ = D ^ 2 * u ^ 8 * h ^ 2 * u := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hu'

/-- Scalar form of the last curvature inequality after absorption, X = u⁴. -/
def FinalEstimate (C e h u : ℝ) : Prop :=
  (u ^ 4) ^ 2 ≤ C * (e * Real.sqrt (1 + u ^ 4 / h) +
    e ^ 2 / (u * h) + e ^ 2 * u ^ 3 / h ^ 2)

/-- A finite, explicit bound. In applications v = A^(1/8) and both C and D
are independent of the contact point along the chosen subsequence. -/
theorem multiplier_le (he : 0 ≤ e) (hh : 0 < h) (hu : 0 < u) (hu' : u ≤ 1)
    (hv : 1 ≤ v) (hD : 1 ≤ D) (hC : 0 ≤ C)
    (ha : v * e ≤ D * u ^ 8) (hb : v * e ≤ D * h * u ^ 3)
    (hc : (v * e) ^ 2 ≤ D * h * u ^ 12) (hf : FinalEstimate C e h u) :
    v ≤ C * (2 * D + 2 * D ^ 2) := by
  have hD0 : 0 ≤ D := by linarith
  have hv0 : 0 ≤ v := by linarith
  have h1 := sqrt_term he hh hu hv0 hD ha hc
  have h2 := single_pole he hh hu hu' hv hD0 ha hb
  have h3 := double_pole he hh hu hu' hv hD0 hb
  unfold FinalEstimate at hf
  apply le_of_mul_le_mul_right _ (show 0 < u ^ 8 by positivity)
  calc
    v * u ^ 8 = v * (u ^ 4) ^ 2 := by ring
    _ ≤ v * (C * (e * Real.sqrt (1 + u ^ 4 / h) +
          e ^ 2 / (u * h) + e ^ 2 * u ^ 3 / h ^ 2)) := mul_le_mul_of_nonneg_left hf hv0
    _ = C * (v * e * Real.sqrt (1 + u ^ 4 / h) +
          v * (e ^ 2 / (u * h)) + v * (e ^ 2 * u ^ 3 / h ^ 2)) := by ring
    _ ≤ C * (2 * D * u ^ 8 + D ^ 2 * u ^ 8 + D ^ 2 * u ^ 8) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hC
    _ = C * (2 * D + 2 * D ^ 2) * u ^ 8 := by ring

end Visibility.Contact
