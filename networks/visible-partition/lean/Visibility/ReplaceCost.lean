module
public import Visibility.ResampleLabels

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Perturb
variable {n : ℕ} {L : Type*} {f f' : L → ℝ} {d B δ : ℝ}

def labelCost (B δ : ℝ) (c : Fin n → Bool) := δ + 2*B/n * ∑ i, bit (c i)

theorem replace_cost (hn : 0 < (n:ℝ)) (hf : ∀ a, |f a| ≤ B)
    (ht : ∀ a, |f' a - f a| ≤ δ) (X : Score n) (c : Fin n → Bool) (y x : Labels n L)
    (g : Graph n) :
    correlation f' X (replace c y x,g) ≤ correlation f X (x,g) + labelCost B δ c := by
  have ha (i) : |f (replace c y x i) - f (x i)| ≤ 2*B*bit (c i) := by
    unfold replace bit
    cases c i
    · simp
    · simp only [↓reduceIte,mul_one]
      exact (abs_sub _ _).trans (by linarith [hf (y i),hf (x i)])
  have he (i) : |(X g i).val*f' (replace c y x i) - (X g i).val*f (x i)| ≤
      δ + 2*B*bit (c i) := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (score_le _ _ _)).trans
      ((abs_sub_le _ (f (replace c y x i)) _).trans (add_le_add (ht _) (ha i)))
  have hb : |signedSum f' X (replace c y x,g) - signedSum f X (x,g)| ≤
      (n:ℝ)*δ + 2*B*∑ i, bit (c i) := by
    rw [signedSum,signedSum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  unfold correlation labelCost
  rw [abs_div,abs_div,abs_of_pos hn,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',
    add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hn.ne']
  linarith [abs_sub_abs_le_abs_sub (signedSum f' X (replace c y x,g)) (signedSum f X (x,g))]

theorem cost_mean (hn : 0 < (n:ℝ)) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    (mask d (Fin n)).expect (labelCost B δ) = δ + 2*B*d := by
  unfold labelCost
  simp only [expect_add,expect_const,expect_mul_left,expect_sum,bit_mean hd,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end Perturb
end Visibility
