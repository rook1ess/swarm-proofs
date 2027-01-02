module

public import Astra.WidthLower

@[expose] public section
noncomputable section
namespace Astra.Width
open Real

structure Scale (R d w : ℝ) (j : ℕ) : Prop where
  root : 1 ≤ R
  rate : d ∈ Set.Ioc (0:ℝ) 1
  size : w ∈ Set.Ioc (0:ℝ) 1
  start : R ≤ j
  bias : 1 ≤ d*w^8*R
  inverse : 1 ≤ d*w^12*j
  ratio : R^2 ≤ d*w^5*(j:ℝ)^2

variable {R d w : ℝ} {j : ℕ}

theorem short_ratio (hd : d ∈ Set.Ioc (0:ℝ) 1) (hw : w ∈ Set.Ioc (0:ℝ) 1)
    (hR : 0 < R) (h : R*√R ≤ d^2*w^4*j*√j) :
    R^2 ≤ d*w^5*(j:ℝ)^2 := by
  have hz := hd.1
  have hv := hw.1
  have he := pow_le_pow_left₀ (show 0 ≤ R*√R by positivity) h 2
  rw [mul_pow,sq_sqrt hR.le,mul_pow _ (√j),sq_sqrt (Nat.cast_nonneg _)] at he
  have hh : R^3 ≤ d^4*w^8*(j:ℝ)^3 := by linarith only [he]
  apply le_of_pow_le_pow_left₀ (n := 3) (by positivity) (by positivity)
  have ht : d^8*w^16 ≤ d^3*w^15 :=
    mul_le_mul (pow_le_pow_of_le_one hd.1.le hd.2 (by decide))
      (pow_le_pow_of_le_one hw.1.le hw.2 (by decide)) (by positivity) (by positivity)
  calc
    _ = (R^3)^2 := by ring
    _ ≤ (d^4*w^8*(j:ℝ)^3)^2 := pow_le_pow_left₀ (by positivity) hh 2
    _ = d^8*w^16*(j:ℝ)^6 := by ring
    _ ≤ d^3*w^15*(j:ℝ)^6 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

theorem scale_of_forcing (hR : 1 ≤ R) (hj : R ≤ (j:ℝ))
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hw : w ∈ Set.Ioc (0:ℝ) 1)
    (ha : 1 ≤ d^2*w^8*R)
    (hb : 18*slope R j ≤ d^2/2*(w^4+j/R^2)) :
    Scale R d w j := by
  have hp := zero_lt_one.trans_le hR
  have ht := hd.1
  have hz := hw.1
  have hi : d^2 ≤ d := pow_le_of_le_one hd.1.le hd.2 (by decide)
  have hs : 1 ≤ d*w^4*√R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,sq_sqrt hp.le]
    exact ha.trans_eq (by ring)
  have hs' : 1 ≤ d*w^8*R := ha.trans (by gcongr)
  have hn : 1 ≤ d*w^12*(R*√R) := by
    have he := one_le_mul_of_one_le_of_one_le hs' hs
    apply he.trans
    calc
      _ = d^2*(w^12*(R*√R)) := by ring
      _ ≤ d*(w^12*(R*√R)) := by gcongr
      _ = _ := by ring
  have hu : (j:ℝ) ≤ R^2*w^4 → 18*slope R j ≤ d^2*w^4 := by
    intro hk
    have he : (j:ℝ)/R^2 ≤ w^4 := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    exact hb.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
      (show 0 ≤ d^2/2 by positivity)).trans_eq (by ring))
  refine ⟨hR,hd,hw,hj,hs',?_,?_⟩
  · rcases le_total (R*√R) (j:ℝ) with he|he
    · exact hn.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hx : √R ≤ R*w^4 := by
      have h₁ := mul_le_mul_of_nonneg_left hs (sqrt_nonneg R)
      have h₂ := mul_le_of_le_one_left (show 0 ≤ R*w^4 by positivity) hd.2
      have h₃ := congrArg (fun z => d*w^4*z) (sq_sqrt hp.le)
      linarith only [h₁,h₂,h₃]
    have hy := hu (he.trans ((mul_le_mul_of_nonneg_left hx hp.le).trans_eq (by ring)))
    have ht' := pow_le_pow_left₀ (sqrt_nonneg _) ((middle hp hj he).trans
      (mul_le_mul_of_nonneg_right hy (sqrt_nonneg _))) 2
    rw [sq_sqrt (sqrt_nonneg _),mul_pow _ (√j),sq_sqrt (Nat.cast_nonneg _)] at ht'
    apply hs.trans
    apply (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ d*w^4)).trans
    calc
      _ = d^5*(w^12*j) := by ring
      _ ≤ d*(w^12*j) := mul_le_mul_of_nonneg_right
        (pow_le_of_le_one hd.1.le hd.2 (by decide)) (by positivity)
      _ = _ := by ring
  rcases le_total (j:ℝ) (R^2*w^4) with he|he
  · exact short_ratio hd hw hp ((long hp hj).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu he) (Nat.cast_nonneg _)) (sqrt_nonneg _)))
  have hx : R ≤ d*w^4*j := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (show 0 ≤ d*w^4 by positivity))
    linarith only [mul_le_mul_of_nonneg_right hs' hp.le]
  apply (pow_le_pow_left₀ hp.le hx 2).trans
  rw [mul_pow,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hi
    (pow_le_pow_of_le_one hz.le hw.2 (by decide)) (by positivity) ht.le) (by positivity)

end Astra.Width
