module

public import Astra.SoftMark

@[expose] public section
noncomputable section
namespace Astra.Binary
open Function FiniteLaw Signal

variable {I X : Type*} [Fintype I] [DecidableEq I] {t h : ℝ}

theorem variance_rare (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {m : ℝ} (hm : ∀ i, p i ≤ m) (f : Obs I → ℝ) (D : Obs I → I → ℝ)
    (hD : ∀ g i, 0 ≤ D g i)
    (hf : ∀ g i, g i = false → (f (toggle i g)-f g)^2 ≤ D g i) :
    let P := pi fun i => coin (p i)
    P.covariance f f ≤ 2*m*P.expect (fun g => ∑ i, D g i) := by
  intro P
  let q i := coin (p i)
  apply (var_resample q f).trans
  rw [expect_fintype_sum _ (fun i g => D g i),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold resample
  rw [← average_invariant q i,← average_invariant q i (fun g => D g i),← expect_mul_left]
  apply expect_mono
  intro g
  have ha := hf (update g i false) i (update_self _ _ _)
  simp only [toggle,update_self,Bool.not_false,update_idem] at ha
  have hv := hp i
  have h0 : 0 ≤ 1-p i := by linarith [hv.2]
  have hh := hv.1.trans (hm i)
  unfold average q
  simp only [coin_mean hv,update_idem,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,
    zero_add,add_zero]
  rw [sub_sq_comm (f (update g i false))]
  calc
    _ = 2*p i*((1-p i)*(f (update g i true)-f (update g i false))^2) := by ring
    _ ≤ 2*m*((1-p i)*D (update g i false) i) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hm i) (by norm_num))
        (mul_le_mul_of_nonneg_left ha h0) (mul_nonneg h0 (sq_nonneg _)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg hv.1 (hD _ _))) (by positivity)

variable [Fintype X] {w : X → I → ℝ} (s : Small t h) (hw : Bounded w h)

theorem flip_mean (p : FiniteLaw X) (g : Obs I) (i : I) (hg : g i = false) :
    (signal s hw).logMix p (toggle i g)-(signal s hw).logMix p g =
      Real.log (((signal s hw).revise p g).expect fun x => oddsRatio t (w x i)) := by
  let K := signal s hw
  have he (x : X) : K.lr x (toggle i g)/K.lr x g = oddsRatio t (w x i) := by
    rw [← Real.exp_log (div_pos (K.pos x (toggle i g)) (K.pos x g)),
        ← Real.exp_log (odds_bounds s (hw x i).1 (hw x i).2).1]
    congr 1
    rw [Real.log_div (K.pos _ _).ne' (K.pos _ _).ne']
    exact signal_flip s hw x g i hg
  rw [logMix,logMix,← Real.log_div (K.mix_pos p _).ne' (K.mix_pos p _).ne']
  congr 1
  change K.mix p (toggle i g)/K.mix p g =
    (K.revise p g).expect (fun x => oddsRatio t (w x i))
  rw [mix,expect,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  change _ * K.lr x _ / _ = (p.weight x * K.lr x g / K.mix p g) * oddsRatio t (w x i)
  rw [← he]
  have := K.pos x g
  have := K.mix_pos p g
  field_simp

end Astra.Binary
