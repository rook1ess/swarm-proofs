module
public import Visibility.ContactScale
public import Mathlib.Tactic.NormNum

/-! Recover all three scales for the closing comparison from the actual powers
of the penalty. Only its value before the cut-off is used. -/

@[expose] public section
noncomputable section
namespace Visibility.Contact

variable {e h u v K A : ℝ}

/-- The negative derivative of p where 2h ≤ √(A ε). -/
def penaltyCore (A e h : ℝ) : ℝ :=
  Real.sqrt A * ((e / (e + h)) ^ ((4 : ℝ) / 3) +
    e ^ ((2 : ℝ) / 3) / (e + h) ^ ((1 : ℝ) / 3))

theorem cube_thirds {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (x ^ ((m : ℝ) / 3)) ^ 3 = x ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    show ((m : ℝ) / 3) * ↑(3 : ℕ) = (m : ℝ) by norm_num, Real.rpow_natCast]

theorem self_le_pow {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) : x ≤ x ^ n := by
  simpa only [pow_one] using pow_le_pow_right₀ hx hn

/-- Cubing each of the two positive contributions clears all fractional powers. -/
theorem core_bounds (he : 0 ≤ e) (hh : 0 < h) (hu : 0 < u) (hK : 1 ≤ K)
    (hp : penaltyCore (v ^ 8) e h ≤ K * u ^ 4) :
    v ^ 3 * e ≤ K * u ^ 3 * (e + h) ∧
    v ^ 12 * e ^ 2 ≤ K ^ 3 * u ^ 12 * (e + h) := by
  have hK0 : 0 < K := by linarith
  have hs : Real.sqrt (v ^ 8) = v ^ 4 := by
    rw [show v ^ 8 = (v ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  let a := (e / (e + h)) ^ ((4 : ℝ) / 3)
  let b := e ^ ((2 : ℝ) / 3) / (e + h) ^ ((1 : ℝ) / 3)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  unfold penaltyCore at hp
  rw [hs] at hp
  change v ^ 4 * (a + b) ≤ K * u ^ 4 at hp
  have ha' : v ^ 4 * a ≤ K * u ^ 4 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) (by positivity)).trans hp
  have hb' : v ^ 4 * b ≤ K * u ^ 4 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (by positivity)).trans hp
  have ha3 : a ^ 3 = (e / (e + h)) ^ 4 := by
    simpa [a] using cube_thirds (show 0 ≤ e / (e + h) by positivity) 4
  have hb3 : b ^ 3 = e ^ 2 / (e + h) := by
    unfold b
    rw [div_pow]
    have h2 : (e ^ ((2 : ℝ) / 3)) ^ 3 = e ^ 2 := by simpa using cube_thirds he 2
    have h1 : ((e+h) ^ ((1 : ℝ) / 3)) ^ 3 = e+h := by
      simpa using cube_thirds (show 0 ≤ e+h by positivity) 1
    rw [h2, h1]
  constructor
  · have hfour : (v ^ 3 * e) ^ 4 ≤ (K * u ^ 3 * (e + h)) ^ 4 := by
      calc
        _ = (v ^ 4 * a) ^ 3 * (e + h) ^ 4 := by
          rw [mul_pow (v ^ 4) a, ha3, div_pow, mul_assoc,
            div_mul_cancel₀ _ (show (e + h) ^ 4 ≠ 0 by positivity)]
          ring
        _ ≤ (K * u ^ 4) ^ 3 * (e + h) ^ 4 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha' 3) (by positivity)
        _ ≤ K * ((K * u ^ 4) ^ 3 * (e + h) ^ 4) := le_mul_of_one_le_left (by positivity) hK
        _ = _ := by ring
    apply of_squares (by positivity)
    apply of_squares (by positivity)
    rw [← pow_mul, ← pow_mul]
    exact hfour
  · calc
      _ = (v ^ 4 * b) ^ 3 * (e + h) := by
        rw [mul_pow (v ^ 4) b, hb3, mul_assoc,
          div_mul_cancel₀ _ (show e + h ≠ 0 by positivity)]
        ring
      _ ≤ (K * u ^ 4) ^ 3 * (e + h) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb' 3) (by positivity)
      _ = _ := by ring

/-- In the region where the cut-off is one, the inequality ε ≤ h already
follows from the first summand when the multiplier is large. -/
theorem inner_bounds (he : 0 ≤ e) (hh : 0 < h) (hu : 0 < u) (hu' : u ≤ 1)
    (hK : 1 ≤ K) (hv : 2 * K ≤ v) (hp : penaltyCore (v ^ 8) e h ≤ K * u ^ 4) :
    v * e ≤ 2 * K * h * u ^ 3 ∧ (v * e) ^ 2 ≤ 2 * K ^ 3 * h * u ^ 12 := by
  have hK0 : 0 < K := by linarith
  have hv1 : 1 ≤ v := by linarith
  have hv3 : v ≤ v ^ 3 := self_le_pow hv1 (by decide)
  have hu3 : u ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hu.le hu' 3
  obtain ⟨ha, hb⟩ := core_bounds he hh hu hK hp
  have hve := (mul_le_mul_of_nonneg_right hv3 he).trans ha
  have heh : e ≤ h := by
    have hlow := mul_le_mul_of_nonneg_right hv he
    have huK : K * u ^ 3 ≤ K := mul_le_of_le_one_right hK0.le hu3
    have hhigh := mul_le_mul_of_nonneg_right huK (show 0 ≤ e + h by positivity)
    apply le_of_mul_le_mul_left _ hK0
    linarith only [hlow, hve, hhigh]
  have hsum : e + h ≤ 2 * h := by linarith
  constructor
  · calc
      _ ≤ K * u ^ 3 * (e + h) := hve
      _ ≤ K * u ^ 3 * (2 * h) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  · calc
      (v * e) ^ 2 = v ^ 2 * e ^ 2 := mul_pow _ _ _
      _ ≤ v ^ 12 * e ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv1 (by decide)) (by positivity)
      _ ≤ K ^ 3 * u ^ 12 * (e + h) := hb
      _ ≤ K ^ 3 * u ^ 12 * (2 * h) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring

/-- In the transition region use A ε twice, once against 4 h² and once
against K X². There is no need to estimate the cut-off function here. -/
theorem outer_bounds (he : 0 ≤ e) (hh : 0 < h) (hu : 0 < u) (hu' : u ≤ 1)
    (hK : 1 ≤ K) (hv : 1 ≤ v) (ha : v ^ 8 * e ≤ K * u ^ 8)
    (ho : v ^ 8 * e ≤ 4 * h ^ 2) :
    v * e ≤ 2 * K * h * u ^ 3 ∧ (v * e) ^ 2 ≤ 2 * K ^ 3 * h * u ^ 12 := by
  have hK0 : 0 < K := by linarith
  have hv0 : 0 < v := by linarith
  have hve : v * e ≤ v ^ 8 * e := mul_le_mul_of_nonneg_right (self_le_pow hv (by decide)) he
  have hmid : v * e ≤ 2 * K * h * u ^ 4 := by
    apply of_squares (by positivity)
    calc
      (v * e) ^ 2 = v * e * (v * e) := sq _
      _ ≤ 4 * h ^ 2 * (K * u ^ 8) :=
        mul_le_mul (hve.trans ho) (hve.trans ha) (by positivity) (by positivity)
      _ ≤ K * (4 * h ^ 2 * (K * u ^ 8)) := le_mul_of_one_le_left (by positivity) hK
      _ = _ := by ring
  constructor
  · calc
      _ ≤ 2 * K * h * u ^ 4 := hmid
      _ = (2 * K * h * u ^ 3) * u := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hu'
  · calc
      (v * e) ^ 2 = v * e * (v * e) := sq _
      _ ≤ (2 * K * h * u ^ 4) * (K * u ^ 8) :=
        mul_le_mul hmid (hve.trans ha) (by positivity) (by positivity)
      _ ≤ K * ((2 * K * h * u ^ 4) * (K * u ^ 8)) := le_mul_of_one_le_left (by positivity) hK
      _ = _ := by ring

end Visibility.Contact
