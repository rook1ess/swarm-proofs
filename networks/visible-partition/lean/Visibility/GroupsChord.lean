module
public import Visibility.GroupsEdges
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The relative entropy of two intensities as the square of their difference
times a mean of inverse intensities. This compares nearby pairs without losing
the square of the difference. -/

namespace Leaf
open Real intervalIntegral MeasureTheory

/-- The mean of the inverse intensity along the segment, with weight `1-s`. -/
def inverseMean (p q : ℝ) : ℝ := ∫ s in (0:ℝ)..1, (1-s)/(q+s*(p-q))

theorem segment_pos {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < q+s*(p-q) := by
  have e : q+s*(p-q) = (1-s)*q+s*p := by ring
  rw [e]
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]
    simpa using hq
  · have := mul_pos h hp
    have := mul_nonneg (sub_nonneg.mpr hs.2) hq.le
    linarith

theorem inverseMean_continuous {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (fun s : ℝ => (1-s)/(q+s*(p-q))) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  exact (by fun_prop : Continuous fun s : ℝ => 1-s).continuousOn.div
    (by fun_prop : Continuous fun s : ℝ => q+s*(p-q)).continuousOn
    fun s hs => (segment_pos hp hq hs).ne'

theorem kl_inverse {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    intensityKL p q = (p-q)^2*inverseMean p q := by
  let K := fun s : ℝ => (1-s)*((p-q)*(log (q+s*(p-q))-log q))+
    ((q+s*(p-q))*(log (q+s*(p-q))-log q)-(q+s*(p-q))+q)
  have hd (s : ℝ) (hs : s ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt K ((p-q)^2*((1-s)/(q+s*(p-q)))) s := by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h₀ := segment_pos hp hq hs
    have h₁ : HasDerivAt (fun s : ℝ => q+s*(p-q)) (p-q) s := by
      simpa using ((hasDerivAt_id' s).mul_const (p-q)).const_add q
    have h₂ : HasDerivAt (fun s : ℝ => log (q+s*(p-q))-log q) ((p-q)/(q+s*(p-q))) s :=
      (h₁.log h₀.ne').sub_const _
    have h₃ : HasDerivAt (fun s : ℝ => 1-s) (-1) s := (hasDerivAt_id' s).const_sub 1
    refine ((h₃.mul (h₂.const_mul (p-q))).add
      (((h₁.mul h₂).sub h₁).add_const q)).congr_deriv ?_
    generalize q+s*(p-q) = y at h₀
    have h₄ : y*((p-q)/y) = p-q := mul_div_cancel₀ _ h₀.ne'
    have e : -1*((p-q)*(log y-log q))+(1-s)*((p-q)*((p-q)/y))+
        ((p-q)*(log y-log q)+y*((p-q)/y)-(p-q)) = (p-q)^2*((1-s)/y) := by
      rw [h₄]
      ring
    exact e
  have hc : IntervalIntegrable (fun s : ℝ => (p-q)^2*((1-s)/(q+s*(p-q)))) volume 0 1 :=
    (continuousOn_const.mul (inverseMean_continuous hp hq)).intervalIntegrable
  have h := integral_eq_sub_of_hasDerivAt hd hc
  rw [intervalIntegral.integral_const_mul] at h
  unfold inverseMean
  rw [h]
  simp only [K]
  unfold intensityKL
  simp

theorem inverseMean_mono {p q p' q' : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p ≤ p') (h' : q ≤ q') :
    inverseMean p' q' ≤ inverseMean p q := by
  have hp' := hp.trans_le h
  have hq' := hq.trans_le h'
  refine integral_mono_on zero_le_one (inverseMean_continuous hp' hq').intervalIntegrable
    (inverseMean_continuous hp hq).intervalIntegrable fun s hs => ?_
  refine div_le_div_of_nonneg_left (sub_nonneg.mpr hs.2) (segment_pos hp hq hs) ?_
  have e : q+s*(p-q) = (1-s)*q+s*p := by ring
  have e' : q'+s*(p'-q') = (1-s)*q'+s*p' := by ring
  rw [e,e']
  exact add_le_add (mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left h hs.1)

theorem inverseMean_scale {p q a : ℝ} : inverseMean (a*p) (a*q) = inverseMean p q/a := by
  unfold inverseMean
  rw [← intervalIntegral.integral_div]
  congr 1
  funext s
  rw [show a*q+s*(a*p-a*q) = (q+s*(p-q))*a by ring,div_mul_eq_div_div]

theorem inverseMean_upper {p q d : ℝ} (hd : 0 < d) (hp : d ≤ p) (hq : d ≤ q) :
    inverseMean p q ≤ 1/(2*d) := by
  refine (inverseMean_mono hd hd hp hq).trans (le_of_eq ?_)
  unfold inverseMean
  simp only [sub_self,mul_zero,add_zero]
  rw [intervalIntegral.integral_div]
  have h : ∫ s in (0:ℝ)..1, (1-s) = 1/2 := by
    have h₁ := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) (a := 0) (b := 1) 1
    rw [h₁]
    simp
  rw [h]
  field_simp

theorem inverseMean_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 ≤ inverseMean p q :=
  integral_nonneg zero_le_one fun _ hs =>
    div_nonneg (sub_nonneg.mpr hs.2) (segment_pos hp hq hs).le

/-- Comparison with a pair that is not much smaller. Only the change of the
difference enters. -/
theorem kl_compare {p q p' q' d ε η : ℝ} (hd : 0 < d) (hp : d ≤ p) (hq : d ≤ q)
    (hε : ε ∈ Set.Ico (0:ℝ) 1) (hη : 0 < η) (h : (1-ε)*p ≤ p') (h' : (1-ε)*q ≤ q') :
    intensityKL p' q' ≤ 1/(1-ε)*((1+η)*intensityKL p q+
      (1+1/η)/(2*d)*((p'-q')-(p-q))^2) := by
  have hε' : 0 < 1-ε := sub_pos.mpr hε.2
  have hp₀ := hd.trans_le hp
  have hq₀ := hd.trans_le hq
  have p₁ := mul_pos hε' hp₀
  have q₁ := mul_pos hε' hq₀
  have h₁ : inverseMean p' q' ≤ inverseMean p q/(1-ε) := by
    rw [← inverseMean_scale]
    exact inverseMean_mono p₁ q₁ h h'
  have h₂ := inverseMean_upper hd hp hq
  have h₃ := inverseMean_nonneg hp₀ hq₀
  have h₄ : (p'-q')^2 ≤ (1+η)*(p-q)^2+(1+1/η)*((p'-q')-(p-q))^2 := by
    have e : (1+η)*(p-q)^2+(1+1/η)*((p'-q')-(p-q))^2-(p'-q')^2 =
        (η*(p-q)-((p'-q')-(p-q)))^2/η := by field_simp; ring
    have := div_nonneg (sq_nonneg (η*(p-q)-((p'-q')-(p-q)))) hη.le
    linarith
  rw [kl_inverse (p₁.trans_le h) (q₁.trans_le h'),kl_inverse hp₀ hq₀]
  have h₅ := mul_le_mul h₄ h₁ (inverseMean_nonneg (p₁.trans_le h) (q₁.trans_le h'))
    (by positivity)
  refine h₅.trans ?_
  rw [mul_div_assoc',div_eq_inv_mul,← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₆ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ (1+1/η)*((p'-q')-(p-q))^2 by positivity)
  have e : (1+1/η)/(2*d)*((p'-q')-(p-q))^2 = (1+1/η)*((p'-q')-(p-q))^2*(1/(2*d)) := by ring
  rw [e]
  linarith

end Leaf
end Visibility
