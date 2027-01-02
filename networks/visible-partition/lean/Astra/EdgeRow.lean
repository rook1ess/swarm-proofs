module

public import Astra.RowProduct

@[expose] public section
noncomputable section
namespace Astra.Binary
open Function FiniteLaw Signal

variable {X I : Type*} [Fintype I] [DecidableEq I] {t h : ℝ} {w : X → I → ℝ}
  (s : Small t h) (hw : Bounded w h)

theorem coin_center {p q r : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (coin r).expect (fun b => (coin q).weight b / (coin p).weight b) =
      1 + (q-p)*(r-p)/(p*(1-p)) := by
  rw [coin_mean ⟨hr.1.le,hr.2.le⟩]
  simp only [coin,clip_eq hp.1.le hp.2.le,clip_eq hq.1.le hq.2.le,Bool.false_eq_true,↓reduceIte]
  have h₁ := hp.1
  have h₂ := sub_pos.mpr hp.2
  field_simp
  ring

def factor (t a b c : ℝ) := 1 + (t*b-t*a)*(t*c-t*a)/(t*a*(1-t*a))

theorem cross_trial (x u v : X) :
    (signal s hw).cross x u v = ∏ e, factor t (w x e) (w u e) (w v e) := by
  rw [cross,expect_ratio,signal_send]
  let f e (b : Bool) := (coin (t*w u e)).weight b / (coin (t*w x e)).weight b
  have he (g : Obs I) : (signal s hw).ratio x u g = ∏ i, f i (g i) := by
    simp only [ratio,signal,div_div_div_cancel_right₀ (null_pos s.domain g).ne']
    simp only [trial,pi,f,Finset.prod_div_distrib]
  change (trial (w v) t).expect _ = _
  rw [funext he,trial,expect_pi_product _ f]
  exact Finset.prod_congr rfl fun e _ => coin_center (valid s hw x e) (valid s hw u e)
    (valid s hw v e)

theorem abs_factor {l a : ℝ} (hl : 0 < l) (ha : a ∈ Set.Icc l h)
    (b c : ℝ) (s : Small t h) :
    |factor t a b c-1| ≤ (2*t/l* |b-a|) * |c-a| := by
  have ht := s.pos
  have hp := hl.trans_le ha.1
  have hd : 1/2 ≤ 1-t*a := by linarith [s.bound ha.2]
  have hd' : 0 < 1-t*a := by linarith
  rw [factor,add_sub_cancel_left,← mul_sub,← mul_sub,abs_div,abs_mul,abs_mul,abs_mul,
    abs_of_pos ht,abs_of_pos (mul_pos (mul_pos ht hp) hd')]
  calc
    _ ≤ (t* |b-a| *(t* |c-a|))/(t*l*(1/2)) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left ha.1 ht.le) hd (by norm_num) (by positivity))
    _ = _ := by field_simp

end Astra.Binary
