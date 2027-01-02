module
public import Visibility.StarFinner
public import Astra.ProductChange

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
open Real Function
variable {I : Type*} [Fintype I] [DecidableEq I]
    {p q : I → ℝ} {d b v : ℝ}

def likelihood (p q : I → ℝ) (x : I → Bool) :=
  ∏ i, coinRatio (p i) (q i) (x i)

def product (p : I → ℝ) := pi fun i => coin (p i)

theorem coin_positive {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (b : Bool) :
    0 < (coin p).weight b := by
  cases b <;> simp [coin,clip_eq hp.1.le hp.2.le,hp.1,hp.2]

theorem product_pos (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) (x : I → Bool) :
    0 < (product p).weight x :=
  Finset.prod_pos fun i _ => coin_positive (hp i) _

theorem output_density (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1) (x : I → Bool) :
    (product q).weight x = (product p).weight x * likelihood p q x := by
  simp only [product,FiniteLaw.pi,likelihood,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => coin_ratio (hp i) (Set.Ioo_subset_Icc_self (hq i)) _

theorem density_pos (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1) (x : I → Bool) : 0 < likelihood p q x :=
  pos_of_mul_pos_right ((product_pos hq x).trans_eq (output_density hp hq x))
    (product_pos hp x).le

theorem density_expect (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1) (f : (I → Bool) → ℝ) :
    (product q).expect f = (product p).expect (fun x => likelihood p q x * f x) := by
  simp only [expect,output_density hp hq,mul_assoc]

theorem inverse_moment (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1) :
    (product p).expect (fun x => 1/likelihood p q x) =
    (product q).expect (fun x => likelihood q p x ^ 2) := by
  rw [density_expect hq hp]
  apply expect_congr
  intro x
  have h : likelihood q p x * likelihood p q x = 1 := by
    apply mul_left_cancel₀ (product_pos hq x).ne'
    rw [← mul_assoc,← output_density hq hp,← output_density hp hq,mul_one]
  rw [← mul_div_assoc, mul_one, div_eq_iff (density_pos hp hq x).ne']
  linear_combination -likelihood q p x * h

theorem second_moment (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) (q : I → ℝ) :
    (product p).expect (fun x => likelihood p q x ^ 2) ≤
    exp (∑ i, (q i-p i)^2/(p i*(1-p i))) := by
  simp only [product,likelihood,← Finset.prod_pow]
  rw [expect_pi_product _ (fun i b => coinRatio (p i) (q i) b ^ 2),exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => expect_nonneg _ fun _ => sq_nonneg _) ?_
  intro i _
  rw [coin_ratio_sq _ (hp i),add_comm]
  exact add_one_le_exp _

theorem sparse_second {w u : I → ℝ} (hv : 0 < v) (hd : 0 < d)
    (hw : ∀ i, w i ∈ Set.Icc d b) (hu : ∀ i, u i ∈ Set.Icc d b)
    (hs : v*b ≤ 1/2) :
    (product (fun i => v*w i)).expect (fun x =>
      likelihood (fun i => v*w i) (fun i => v*u i) x ^ 2) ≤
        exp ((2*v*b/d)*∑ i, |w i-u i|) := by
  have hp (i) : v*w i ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨mul_pos hv (hd.trans_le (hw i).1),
      (mul_le_mul_of_nonneg_left (hw i).2 hv.le).trans_lt (hs.trans_lt (by norm_num))⟩
  apply (second_moment hp _).trans
  rw [exp_le_exp,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hden : v*d*(1/2) ≤ v*w i*(1-v*w i) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hw i).1 hv.le)
      (by linarith [mul_le_mul_of_nonneg_left (hw i).2 hv.le]) (by norm_num) (hp i).1.le
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden).trans
  rw [← mul_sub,mul_pow,← sq_abs (u i-w i),abs_sub_comm]
  have ha : |w i-u i| ≤ b :=
    abs_le.mpr ⟨by linarith [(hw i).1,(hu i).2],by linarith [(hu i).1,(hw i).2]⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (w i-u i))]

end NoiseFloor
end Visibility
