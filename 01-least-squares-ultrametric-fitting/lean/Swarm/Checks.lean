module
public import Mathlib

public section

/-!
Local checks for the squared-error rounding argument (Lean and Mathlib v4.36.0).
These are conditional analytic lemmas. They do not implement clustering, prove
the tree-tail estimates, establish LP feasibility, or bound running time.
-/
namespace RoundingChecks

/-- The displacement of a height is at most the distance to either endpoint
and at most one fortieth of the gap. -/
theorem grid_displacement {l r c : ℝ} (hc : 0 ≤ c) (hl : c ≤ l)
    (hr : c ≤ r) (hgap : 40*c ≤ l+r) : 39*c^2 ≤ l*r := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),
    mul_nonneg hc (sub_nonneg.mpr hgap)]

/-- End of the two-band estimate. Here a and b are the target norms on
the two bands. The input norms u, v satisfy the tail energy inequality.
Adding (7u² - 3v²)/128 to the cost and completing both squares gives a
certificate involving only rational coefficients. -/
theorem two_band {a b u v : ℝ} (hab : b^2 = 2*a^2) (huv : 7*u^2 ≤ 3*v^2) :
    a^2 + b^2 ≤ 779*((a-u)^2 + (b-v)^2) := by
  linarith only [hab, huv, sq_nonneg (135*u - 128*a),
    sq_nonneg (125*v - 128*b), sq_nonneg a]

/-- The same bound on the two actual vector errors. -/
theorem two_band_vectors {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (a u : E) (b v : F) (hab : ‖b‖^2 = 2*‖a‖^2) (huv : 7*‖u‖^2 ≤ 3*‖v‖^2) :
    ‖a‖^2 + ‖b‖^2 ≤ 779*(‖a-u‖^2 + ‖b-v‖^2) := by
  have h₁ : (‖a‖ - ‖u‖)^2 ≤ ‖a-u‖^2 := by
    rw [← sq_abs (‖a‖ - ‖u‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le a u) 2
  have h₂ : (‖b‖ - ‖v‖)^2 ≤ ‖b-v‖^2 := by
    rw [← sq_abs (‖b‖ - ‖v‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le b v) 2
  linarith only [two_band hab huv, h₁, h₂]

/-- The positive and negative sign errors together cost at most one
squared difference, including when either input is zero. -/
theorem split_sign (x y : ℝ) :
    (max x 0 - max y 0)^2 + (max (-x) 0 - max (-y) 0)^2 ≤ (x-y)^2 := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hx),
        max_eq_right (neg_nonpos.mpr hy)]
    simp
  · rw [max_eq_left hx, max_eq_right hy, max_eq_right (neg_nonpos.mpr hx),
        max_eq_left (neg_nonneg.mpr hy)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hy]
  · rw [max_eq_right hx, max_eq_left hy, max_eq_left (neg_nonneg.mpr hx),
        max_eq_right (neg_nonpos.mpr hy)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]
  · rw [max_eq_right hx, max_eq_right hy, max_eq_left (neg_nonneg.mpr hx),
        max_eq_left (neg_nonneg.mpr hy)]
    exact le_of_eq (by ring)

/-- Combine the two signed bounds with the grid factor. -/
theorem combine_bounds {ep en cp cn B opt : ℝ}
    (hp : ep ≤ 779*cp) (hn : en ≤ 779*cn) (hs : cp+cn ≤ B)
    (hg : 39*B ≤ 40*opt) (ho : 0 ≤ opt) : ep+en ≤ 800*opt := by
  linarith only [hp, hn, hs, hg, ho]

/-- A whole height class, with arbitrary multiplicities represented by the indices.
The hypotheses record the mean condition and the gap in the input grid.
This proves the cost comparison after rounding that class, not the existence
of a feasible optimal ultrametric with those properties. -/
theorem grid_bucket {ι : Type*} (s : Finset ι) (x : ι → ℝ) (l v r q : ℝ)
    (hmean : ∑ i ∈ s, (x i - v) = 0)
    (hgap : ∀ i ∈ s, 0 ≤ (x i - l) * (x i - r))
    (hl : |q-v| ≤ v-l) (hr : |q-v| ≤ r-v) (hc : 40*|q-v| ≤ r-l) :
    39 * (∑ i ∈ s, (x i-q)^2) ≤ 40 * (∑ i ∈ s, (x i-v)^2) := by
  have hd := grid_displacement (abs_nonneg (q-v)) hl hr (by linarith)
  rw [sq_abs] at hd
  have h : (∑ i ∈ s, (39*(x i-q)^2 - 40*(x i-v)^2)) ≤
      ∑ i ∈ s, (2*v-l-r-78*(q-v))*(x i-v) := by
    refine Finset.sum_le_sum fun i hi => ?_
    linarith only [hd, hgap i hi]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hmean, mul_zero] at h
  exact sub_nonpos.mp h

/-- Weighted finite version of the norm estimate. Each index represents one
edge and a quantile interval, w its length and t the indicator of the band.
No integrals or irrational constants enter the proof. -/
theorem band_sum {ι : Type*} (s : Finset ι) (w t a y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, t i = 0 ∨ t i = 1)
    (hb : (∑ i ∈ s, w i * ((3*t i-1)*(a i)^2)) = 0)
    (he : (∑ i ∈ s, w i * ((10*t i-3)*(y i)^2)) ≤ 0) :
    (∑ i ∈ s, w i * (a i)^2) ≤ 779 * ∑ i ∈ s, w i * (a i - y i)^2 := by
  have cert : (∑ i ∈ s, (8320 * (w i * (a i)^2) +
      163840 * (w i * ((3*t i-1)*(a i)^2)))) ≤
      ∑ i ∈ s, (6480000 * (w i * (a i - y i)^2) +
      50625 * (w i * ((10*t i-3)*(y i)^2))) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rcases ht i hi with h | h
    · rw [h]
      linarith only [mul_nonneg (hw i hi) (sq_nonneg (125*y i-128*a i))]
    · rw [h]
      linarith only [mul_nonneg (hw i hi) (sq_nonneg (135*y i-128*a i))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hb] at cert
  have hn : 0 ≤ ∑ i ∈ s, w i * (a i - y i)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  linarith only [cert, he, hn]

/-- For one sign, each t i selects the corresponding third of the quantile
range. Balance means that third has exactly one third of the target energy.
The final field is the tail energy hypothesis from equation (9). -/
structure BandData {ι : Type*} (s : Finset ι) (w t a y : ι → ℝ) : Prop where
  indicator : ∀ i ∈ s, t i = 0 ∨ t i = 1
  balance : (∑ i ∈ s, w i * ((3*t i-1)*(a i)^2)) = 0
  tail : (∑ i ∈ s, w i * ((10*t i-3)*(y i)^2)) ≤ 0

/-- Conditional last step for arbitrary finite weighted data.
Index i represents an edge and a quantile interval on which all heights are
constant. U is the rounded height, D the input and H the relaxed height.
The two BandData hypotheses and the grid comparison remain obligations
for an end-to-end algorithm proof. No complexity statement is made. -/
theorem finite_rounding_bound {ι : Type*} (s : Finset ι) (w U D H tp tn : ι → ℝ)
    (opt : ℝ) (ho : 0 ≤ opt) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hp : BandData s w tp (fun i => max (U i - D i) 0) (fun i => max (U i - H i) 0))
    (hn : BandData s w tn (fun i => max (-(U i - D i)) 0) (fun i => max (-(U i - H i)) 0))
    (hg : 39 * (∑ i ∈ s, w i * (H i - D i)^2) ≤ 40 * opt) :
    (∑ i ∈ s, w i * (U i - D i)^2) ≤ 800 * opt := by
  have pe := band_sum s w tp (fun i => max (U i - D i) 0)
    (fun i => max (U i - H i) 0) hw hp.indicator hp.balance hp.tail
  have ne := band_sum s w tn (fun i => max (-(U i - D i)) 0)
    (fun i => max (-(U i - H i)) 0) hw hn.indicator hn.balance hn.tail
  have eq : (∑ i ∈ s, w i * (U i - D i)^2) =
      (∑ i ∈ s, w i * (max (U i - D i) 0)^2) +
      (∑ i ∈ s, w i * (max (-(U i - D i)) 0)^2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (U i - D i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
  rw [eq]
  refine combine_bounds pe ne ?_ hg ho
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  have h := split_sign (U i - D i) (U i - H i)
  rwa [show U i - D i - (U i - H i) = H i - D i by ring] at h

#print axioms grid_displacement
#print axioms grid_bucket
#print axioms two_band
#print axioms two_band_vectors
#print axioms split_sign
#print axioms combine_bounds
#print axioms band_sum
#print axioms finite_rounding_bound

end RoundingChecks
end
