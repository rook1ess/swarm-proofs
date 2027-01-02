module

public import Astra.Prediction

@[expose] public section
noncomputable section
namespace Astra.Binary
open FiniteLaw
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
  {w : X → I → ℝ} {t h l : ℝ} (p : FiniteLaw X)

/-- Per-observation error, uniform over the prior. -/
def fee (l h : ℝ) := slopeCost l h + 4*h^3

theorem fee_pos (hl : 0 < l) (hh : 0 < h) : 0 < fee l h := by
  unfold fee slopeCost; positivity

theorem edge_error (s : Small t h) (hl : 0 < l) (hw : ∀ x i, w x i ∈ Set.Icc l h) (i : I) :
    |(obsLaw p w t).expect (fun g => edgeRate p w t g i) -
      (obsLaw p w t).expect (fun g => score (post p w t g) w i)| ≤ t*fee l h := by
  have hp : Bounded w h := fun x j => ⟨hl.trans_le (hw x j).1,(hw x j).2⟩
  have hh := s.hpos
  have ht := s.pos
  rw [← expect_sub]
  have he (g) : |edgeRate p w t g i - score (post p w t g) w i| ≤
      t*slopeCost l h + 4*h^2*present i g := by
    cases hg : g i
    · simpa only [edgeRate,hg,Bool.false_eq_true,↓reduceIte,predict,score,present,mul_zero,add_zero]
        using Λ_bias (post p w t g) s hl (fun x => w x i) (fun x => hw x i)
    · have hm := (post p w t g).expect_interval (fun x => hw x i)
      have hpos := hl.trans_le hm.1
      simp only [edgeRate,hg,↓reduceIte,present,mul_one,score,zero_sub,abs_neg,
        abs_of_nonneg (Λ_nonneg hpos)]
      exact (Λ_cap s.top ⟨hpos,by linarith [hm.2]⟩).trans
        (le_add_of_nonneg_left (by unfold slopeCost; positivity))
  refine ((obsLaw p w t).abs_expect_dom he).trans ?_
  rw [expect_add,expect_const,expect_mul_left]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (obs_present p s hp i)
    (show 0 ≤ 4*h^2 by positivity)) _).trans_eq (by unfold fee; ring)

def intensity (p : FiniteLaw X) (w : X → I → ℝ) (t : ℝ) :=
  (obsLaw p w t).expect (fun g => ∑ i, score (post p w t g) w i)

theorem gradient_error (s : Small t h) (hl : 0 < l) (hw : ∀ x i, w x i ∈ Set.Icc l h) :
    |gradient p w t - intensity p w t| ≤ (Fintype.card I : ℝ) * (t*fee l h) := by
  rw [gradient,intensity,expect_fintype_sum _ (fun i g => edgeRate p w t g i),
    expect_fintype_sum _ (fun i g => score (post p w t g) w i),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => edge_error p s hl hw i)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using he

end Astra.Binary
