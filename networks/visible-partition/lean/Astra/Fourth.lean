module

public import Astra.Expansion

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

def quartic (a : ℝ) := a^4-4*a+3

theorem quartic_eq (a : ℝ) : quartic a = (a-1)^2*(a^2+2*a+3) := by unfold quartic; ring

theorem quartic_lower {a : ℝ} (ha : 0 ≤ a) :
    (a-1)^2+(a-1)^4 ≤ quartic a := by
  unfold quartic
  linarith [mul_nonneg (sq_nonneg (a-1)) (show 0 ≤ 4*a+1 by linarith)]

theorem young_abs {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    |a| * |b| ≤ a^2/r+r*b^2 := by
  have h := sq_nonneg (|a| - r * |b|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at h
  field_simp
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg b)]

/-- The denominator error for the third moment only needs a reference-law
    fourth moment. The posterior fourth moment need not be propagated. -/
theorem cube_error {z a b q r : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ q)
    (hu : |1+b| ≤ q) (hq : 1 ≤ q) (hr : 0 < r) (he : z*b = a-z) :
    |z*b^3 - (a-1)^3| ≤
      (q^2*(1+3/r))*(z-1)^2 + (3*q^2*r)*quartic a := by
  let x := a-1
  let d := z-1
  have hid : z*b^3 - x^3 = -d*(b^2+x*(1+b)*(b+x)) := by
    have h₁ : z*b-x = -d := by unfold x d; linarith
    have h₂ : b-x = -d*(1+b) := by unfold x d; linarith
    linear_combination b^2*h₁ + x*(b+x)*h₂
  have hbb : |b| ≤ |x| + q * |d| := by
    have hh : b = x + (-d)*(1+b) := by unfold x d; linarith
    calc
      _ ≤ |x| + |(-d)*(1+b)| := by
        conv_lhs => rw [hh]
        exact abs_add_le _ _
      _ ≤ _ := by rw [abs_mul,abs_neg,mul_comm]; gcongr
  have h₀ : 0 ≤ q := by linarith
  have h1 : |b^2| ≤ q*(|x|+q * |d|) := by
    rw [abs_pow,sq]; exact mul_le_mul hb hbb (abs_nonneg _) h₀
  have h2 : |x*(1+b)*(b+x)| ≤ |x| * q*(q+|x|) := by
    rw [abs_mul,abs_mul]
    have h3 := (abs_add_le b x).trans (add_le_add hb le_rfl)
    gcongr
  have h3 : |b^2+x*(1+b)*(b+x)| ≤ q^2*(|d|+2 * |x|+|x| * |x|) := by
    apply (abs_add_le _ _).trans
    apply (add_le_add h1 h2).trans
    linarith [mul_le_mul_of_nonneg_right (show q ≤ q^2 by nlinarith) (abs_nonneg x),
      mul_le_mul_of_nonneg_right (show q ≤ q^2 by nlinarith) (sq_nonneg |x|)]
  have h4 : |d| * (|d|+2 * |x|+|x| * |x|) ≤
      (1+3/r)*d^2 + (3*r)*quartic a := by
    have h := young_abs hr d (x^2)
    rw [abs_of_nonneg (sq_nonneg x)] at h
    have hq' : x^2+x^4 ≤ quartic a := quartic_lower ha
    rw [← sq |x|,sq_abs]
    have he' : |d| * |d| = d^2 := by rw [← sq,sq_abs]
    have hy := young_abs hr d x
    simp only [div_eq_mul_inv] at h hy ⊢
    linarith [mul_le_mul_of_nonneg_left hq' hr.le, mul_nonneg hr.le (sq_nonneg x),
      mul_nonneg hr.le (show 0 ≤ x^4 by positivity)]
  change |z*b^3 - x^3| ≤ _ * d^2 + _
  rw [hid,abs_mul,abs_neg]
  apply (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans
  linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg q)]

namespace Sym
variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
  {μ : Law L} {t : ℝ}

def fourthCap := (S.upper^2+2*S.upper+3)*(qreal L-1)

omit [DecidableEq L] in
theorem fourthCap_pos : 0 < S.fourthCap := by
  have := S.upper_ge
  exact mul_pos (by nlinarith) (qlarge L)

def fourthExponent (μ : Law L) (t : ℝ) (a : L) :=
  t*((∫ u, S.row a u ^ 4 ∂μ.toMeasure)-1)

theorem fourth_bound (h : Invariant μ) (hm : Centered μ) (ht : 0 ≤ t)
    (hr : t*S.r^2 ≤ 1) (a : L) :
    S.fourthExponent μ t a ∈ Set.Icc (0 : ℝ) (S.fourthCap*sqSignal μ) := by
  let f := fun u => quartic (S.row a u)
  let b := S.upper^2+2*S.upper+3
  have hu (u : Msg L) : f u ≤ b*S.r^2 * (bias a u*bias a u) := by
    have he : S.row a u - 1 = S.r*bias a u := by unfold row bias; ring
    have ha : S.row a u ^ 2 + 2*S.row a u + 3 ≤ b := by
      unfold b
      nlinarith [S.row_upper a u, S.row_pos a u]
    unfold f
    rw [quartic_eq,he]
    exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans_eq (by ring)
  have hp (u : Msg L) : 0 ≤ f u :=
    le_trans (by positivity) (quartic_lower (S.row_pos a u).le)
  have hi := compact_int (μ := μ.toMeasure) (S.row_cont a)
  have hj : Integrable (fun u => S.row a u ^ 4) μ.toMeasure :=
    compact_int ((S.row_cont a).pow 4)
  have hk : Integrable (fun u => S.row a u ^ 4 - 4*S.row a u) μ.toMeasure :=
    hj.sub (hi.const_mul _)
  have hf : Integrable f μ.toMeasure := hk.add (integrable_const _)
  have he : S.fourthExponent μ t a = t * ∫ u, f u ∂μ.toMeasure := by
    unfold f quartic fourthExponent
    rw [integral_add hk (integrable_const _),integral_sub hj (hi.const_mul _),
      integral_const_mul,S.row_mean hm]
    congr 1
    simp; ring
  rw [he]
  refine ⟨mul_nonneg ht (integral_nonneg hp),?_⟩
  have hl := integral_mono hf
    ((compact_int (f := fun u => bias a u*bias a u) ((bias_cont a).mul (bias_cont a))).const_mul
      (b*S.r^2)) hu
  rw [integral_const_mul] at hl
  change _ ≤ b*S.r^2*second μ a a at hl
  rw [diag_sym h] at hl
  apply (mul_le_mul_of_nonneg_left hl ht).trans
  have hh := mul_le_of_le_one_left (mul_nonneg S.fourthCap_pos.le (signal_nonneg μ)) hr
  unfold fourthCap at *
  unfold b
  linarith

end Sym
end Astra
