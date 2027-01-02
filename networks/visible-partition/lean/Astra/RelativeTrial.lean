module

public import Astra.StarBound

@[expose] public section
noncomputable section
namespace Astra.Binary
open FiniteLaw Signal

variable {X I : Type} [Fintype I] [DecidableEq I] {t h : ℝ} {w : X → I → ℝ}
    (s : Small t h) (hw : Bounded w h) {v : I → ℝ} (hv : Valid v t)

def relativeTrial : Signal X (Obs I) where
  base := trial v t
  lr x y := (trial (w x) t).weight y/(trial v t).weight y
  pos x y := div_pos (trial_pos (valid s hw x) _) (trial_pos hv _)
  avg x := by
    change ∑ g, (trial v t).weight g*((trial (w x) t).weight g/(trial v t).weight g) = _
    simp only [mul_div_cancel₀ _ (trial_pos hv _).ne',total]

theorem relative_send : (relativeTrial s hw hv).send = kernel w t := by
  funext x; apply ext_weight; intro y
  exact mul_div_cancel₀ _ (trial_pos hv y).ne'

def starTerm (t a b c : ℝ) := t/(a*(1-t*a))*((b-a)*(c-a))

theorem relative_overlap (x u : X) :
    (relativeTrial s hw hv).lrProduct x u ≤
      Real.exp (∑ i, starTerm t (v i) (w x i) (w u i)) := by
  let R := relativeTrial s hw hv
  have he : R.lrProduct x u = (trial (w x) t).expect (R.lr u) := by
    rw [lrProduct,← send_expect,show R.send = _ from relative_send s hw hv]
    rfl
  rw [he]
  let f i (b : Bool) := (coin (t*w u i)).weight b/(coin (t*v i)).weight b
  have hr (y) : R.lr u y = ∏ i, f i (y i) := by
    simp only [R,relativeTrial,trial,pi,f,Finset.prod_div_distrib]
  rw [funext hr,trial,expect_pi_product _ f,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => expect_nonneg _ fun b =>
    div_nonneg (nonneg _ _) (nonneg _ _)) ?_
  intro i _
  unfold f
  rw [coin_center (hv i) (valid s hw u i) (valid s hw x i)]
  apply le_trans _ (Real.add_one_le_exp _)
  have hp := (hv i).1
  have ht := s.pos
  have hi := pos_of_mul_pos_right hp ht.le
  have hj := sub_pos.mpr (hv i).2
  apply le_of_eq
  rw [add_comm]
  unfold starTerm
  field_simp

end Astra.Binary
