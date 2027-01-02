module

public import Astra.AwayMark

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Direction Signal

variable {L Y : Type} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype Y] {n : ℕ} [NeZero n]

def SiteLip (f : FiniteLaw (Labels n L) → ℝ) (d : ℝ) :=
  ∀ p q, |f p-f q| ≤ d*sitesGap p q

namespace Sym
variable (S : Sym L) (p : FiniteLaw (Labels n L)) (D : Direction L Y)
    (i : Fin n) (hn : 2 ≤ n)

def decorrelation (p : FiniteLaw (Labels n L)) := Real.sqrt ((Direction.noisy S n).corr p)
def replaceCost := S.amplification+2/S.r

omit [DecidableEq L] in
theorem replaceCost_ge : 1 ≤ S.replaceCost := by
  unfold replaceCost
  exact S.amplification_ge.trans (le_add_of_nonneg_right (div_nonneg (by norm_num) S.hr.1.le))

theorem away_corr :
    p.after (D.awayMark S i hn).send S.decorrelation ≤ S.amplification*S.decorrelation p := by
  let N := Direction.noisy S n
  let R := D.awayMark S i hn
  have hR (x y) : R.lr x y ∈ Set.Icc S.lower S.upper := D.mark_limits S x y
  have h := (corr_read p N R S.lower_pos (one_pos.trans_le S.upper_ge) hR).2
  apply ((p.output R.send).expect_sqrt_le _ (fun _ => N.corr_nonneg _)).trans
  apply (Real.sqrt_le_sqrt h).trans_eq
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (show 0 ≤ S.upper/S.lower from zero_le_one.trans S.amplification_ge)]
  rfl

theorem away_move :
    p.after (D.awayMark S i hn).send (sitesGap p) ≤ 2/S.r*S.decorrelation p := by
  have h := S.move_mark p D
  rw [D.split_mark S i hn] at h
  have he : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 0 ≤ 1/(n:ℝ) := by positivity
  have h₂ : 1/(n:ℝ) ≤ 1/2 := by gcongr
  have hp (K : Labels n L → FiniteLaw Y) : 0 ≤ p.after K (sitesGap p) :=
    p.after_nonneg K (sitesGap_nonneg p)
  have hq : 0 ≤ p.after (D.awayMark S i hn).send (sitesGap p) :=
    p.after_nonneg _ (sitesGap_nonneg p)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  unfold decorrelation
  nlinarith only [h,mul_nonneg h₁ (hp ((D.vertexRead S).atSite i).send),
    mul_le_mul_of_nonneg_right h₂ hq]

theorem away_lip {f : FiniteLaw (Labels n L) → ℝ} {d : ℝ} (hd : 0 ≤ d) (hf : SiteLip f d) :
    |f p-p.after (D.awayMark S i hn).send f| ≤ d*(2/S.r*S.decorrelation p) := by
  let R := D.awayMark S i hn
  unfold after
  rw [← (p.output R.send).expect_const (f p),← expect_sub]
  apply (abs_expect_dom _ (fun y => hf p (p.posterior R.send y))).trans
  rw [expect_mul_left]
  exact mul_le_mul_of_nonneg_left (S.away_move p D i hn) hd

end Sym
end Astra
