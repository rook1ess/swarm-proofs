module
public import Visibility.ModeSquares

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace LocalMoment
open Real Huber Truncation
variable {L I C : Type*} [Fintype L] [Fintype I] [Fintype C]
   {P : FiniteLaw L} {f : I → L → ℝ} {M : SBM L} {N : SBM C}
   {n : ℕ} {t d A B δ ε : ℝ}

open NoiseFloor

theorem coin_ratio_nonnegative {p q : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (y : Bool) : 0 ≤ coinRatio p q y := by
  unfold coinRatio
  split
  · exact div_nonneg hq.1.le hp.1.le
  · exact div_nonneg (sub_nonneg.mpr hq.2.le) (sub_nonneg.mpr hp.2.le)

theorem cross_product {J : Type*} [Fintype J] [DecidableEq J]
    {p q r : J → ℝ} (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1) (hr : ∀ i, r i ∈ Set.Ioo (0:ℝ) 1) :
    (product p).expect (fun g =>
      ((product q).weight g / (product p).weight g) *
      ((product r).weight g / (product p).weight g)) ≤
    exp (∑ i, (q i-p i)*(r i-p i)/(p i*(1-p i))) := by
  have he (g) : (product q).weight g / (product p).weight g = likelihood p q g := by
    rw [output_density hp hq,mul_div_cancel_left₀ _ (product_pos hp g).ne']
  have hf (g) : (product r).weight g / (product p).weight g = likelihood p r g := by
    rw [output_density hp hr,mul_div_cancel_left₀ _ (product_pos hp g).ne']
  simp only [he,hf,likelihood,← Finset.prod_mul_distrib,exp_sum]
  rw [product,expect_pi_product _ (fun i b => coinRatio (p i) (q i) b * coinRatio (p i) (r i) b)]
  apply Finset.prod_le_prod₀
  · exact fun i _ => expect_nonneg _ fun y =>
      mul_nonneg (coin_ratio_nonnegative (hp i) (hq i) y) (coin_ratio_nonnegative (hp i) (hr i) y)
  intro i _
  rw [coin_cross (hp i),add_comm]
  exact add_one_le_exp _

theorem flat_law (h : ∀ a b, N.kernel a b = d) (n : ℕ) (t : ℝ) :
    N.law n t = product (fun _ : Edge n => t*d/n) := by
  apply weights_ext
  intro g
  have he (x : Labels n C) : N.channel t x = product (fun _ : Edge n => t*d/n) := by
    simp only [Model.channel,Model.rate,h,product]
  simp only [Model.law,output,he,expect_const]

theorem flat_cross (h : ∀ a b, N.kernel a b = d)
    (ht : 0 < t) (hd : 0 < d) (hn : 0 < (n:ℝ)) (hu : 2*t*d ≤ n)
    (hv : ∀ (x : Labels n L) e, M.rate t x e ∈ Set.Ioo (0:ℝ) 1)
    (x y : Labels n L) :
    cross M N t x y ≤ exp (t/(d*(n-t*d)) *
      ∑ l : Edge n, interaction (fun a b => M.kernel a b - d) x y l.val.1 l.val.2) := by
  have hp : t*d/n ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hn).mpr (by nlinarith [mul_pos ht hd])⟩
  rw [cross,flat_law h]
  apply (cross_product (fun _ => hp) (hv x) (hv y)).trans
  rw [Finset.mul_sum]
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Model.rate,interaction]
  rw [SmallCoupling.cross_exact hn ht hd hu]
  have hq : 0 < (n:ℝ)-t*d := by nlinarith [mul_pos ht hd]
  field_simp

end LocalMoment
end Visibility
