module

public import Astra.GridBack

@[expose] public section
noncomputable section
namespace Astra.Grid
open FiniteLaw

variable {m j : ℕ} [NeZero m] {g : ℕ → ℝ} {B R : ℝ}

def gapCost (B : ℝ) := 1024*12*(48*B+2304*B)

theorem Curve.scatter_small (h : Curve g B) (m j : ℕ) [NeZero m] :
    Real.sqrt (scatter g m j) ≤ B := by
  have hp := (h.bounds 0).1.trans (h.bounds 0).2
  apply Real.sqrt_le_iff.mpr
  refine ⟨hp,?_⟩
  have he (z : Node m) : (g (index m j z.val)-center g m j)^2 ∈ Set.Icc (0:ℝ) (B^2) :=
    ⟨sq_nonneg _,sq_le_sq.mpr ((h.center_distance m j _).trans (le_abs_self _))⟩
  exact ((law m).expect_interval he).2

theorem Curve.gap_small (h : Curve g B) (m j : ℕ) [NeZero m] :
    widthGap m g j 4 ≤ B := by
  have he (z : Node m) : span g 4 (index m j z.val) ∈ Set.Icc (0:ℝ) B :=
    ⟨h.span_pos _ _,(sub_le_self _ (h.bounds _).1).trans (h.bounds _).2⟩
  exact ((law m).expect_interval he).2

theorem Curve.gap_rate (h : Curve g B) (hR : 12 ≤ R) (hj : R ≤ j) (hm : j ≤ m) :
    widthGap m g j 4 ≤ gapCost B/R := by
  have hb := (h.bounds 0).1.trans (h.bounds 0).2
  have hh : 3*4 ≤ j := by exact_mod_cast hR.trans hj
  have hp : 0 < R := by linarith
  have hv := (Real.sqrt_le_iff.mp (h.scatter_small m j)).2
  have ht := h.span_mean (by omega) hm hb hv hh
  norm_num at ht
  apply ht.trans
  have hl := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 12 by norm_num) hp hj
  have hs := pow_le_one₀ (show (0:ℝ) ≤ 12/j by positivity)
    (hl.trans ((div_le_one hp).mpr hR)) (n := 4)
  unfold gapCost
  have h₁ : 2304*((12:ℝ)/j)^4*B ≤ 2304*B := by
    nlinarith only [mul_le_mul_of_nonneg_right hs hb]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1024))
    (add_le_add_right h₁ (48*B)) (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

end Astra.Grid
