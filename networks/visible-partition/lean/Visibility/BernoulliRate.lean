module
public import Visibility.PredictiveKL

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace GraphKL
open Astra.Binary

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    {s t b d : ℝ} {w : X → I → ℝ} (p : FiniteLaw X)

def baseCost (d b : ℝ) := width d b * (2*b^2) + 2*(2*b+1)^2
def edgeCost (d b : ℝ) := baseCost d b + b*(2*b+1)^2

theorem cost_pos (hd : 0 < d) (hb : 0 < b) : 0 < edgeCost d b := by
  have := width_pos hd hb
  unfold edgeCost baseCost
  positivity

theorem absent_error {g : X → ℝ} (hd : 0 < d) (sm : Small t b)
    (h : ∀ x, g x ∈ Set.Icc d b) :
    |Λ (p.expect fun x => oddsRatio t (g x)) / (1-t) - Λ (p.expect g)| ≤
      t * baseCost d b := by
  let z := p.expect (fun x => oddsRatio t (g x))
  have ht := sub_pos.mpr sm.domain.2
  have hu := odds_range p hd sm h
  have hv := mean_range p hd sm.top h
  have hb : |z - p.expect g| ≤ 2*t*b^2 := by
    rw [← expect_sub]
    exact abs_expect_le _ fun x => odds_bias sm (hd.trans_le (h x).1) (h x).2
  have hh : t/(1-t) ≤ 2*t := by
    rw [div_le_iff₀ ht]
    nlinarith [sm.half,sm.pos]
  apply (abs_sub_le _ (Λ z) _).trans
  have h₁ : |Λ z/(1-t)-Λ z| ≤ 2*t*(2*b+1)^2 := by
    rw [show Λ z/(1-t)-Λ z = t/(1-t)*Λ z by field_simp; ring,abs_mul,
      abs_of_pos (div_pos sm.pos ht)]
    exact mul_le_mul hh (lambda_range hd sm.top hu) (abs_nonneg _) (by linarith [sm.pos])
  have h₂ := (lambda_lip hd sm.top hu hv).trans
    (mul_le_mul_of_nonneg_left hb (width_pos hd sm.hpos).le)
  exact (add_le_add h₁ h₂).trans_eq (by unfold baseCost; ring)

def Box (w : X → I → ℝ) (d b : ℝ) := ∀ x i, w x i ∈ Set.Icc d b

omit [Fintype X] [Fintype I] [DecidableEq I] in
theorem Box.bounded (h : Box w d b) (hd : 0 < d) : Bounded w b :=
  fun x i => ⟨hd.trans_le (h x i).1,(h x i).2⟩

theorem point_error (hd : 0 < d) (sm : Small t b) (hw : Box w d b) (i : I) (g : Obs I) :
    |edgeRate p w t g i - Λ ((post p w t g).expect (fun x => w x i))| ≤
    t * baseCost d b + present i g * (2*b+1)^2 := by
  cases hg : g i
  · simpa only [edgeRate,predict,present,hg,Bool.false_eq_true,↓reduceIte,zero_mul,add_zero]
      using absent_error (post p w t g) hd sm (fun x => hw x i)
  · simp only [edgeRate,present,hg,↓reduceIte,zero_sub,abs_neg,one_mul]
    apply (lambda_range hd sm.top (mean_range _ hd sm.top (fun x => hw x i))).trans
    have := sm.pos
    have := width_pos hd sm.hpos
    exact le_add_of_nonneg_left (by unfold baseCost; positivity)

theorem edge_error (hd : 0 < d) (sm : Small t b) (hw : Box w d b) (i : I) :
    |(obsLaw p w t).expect (fun g => edgeRate p w t g i) - payoff p w (fun x => w x i) t| ≤
      t * edgeCost d b := by
  rw [payoff,← expect_sub]
  have h := (obsLaw p w t).expect_mono (point_error p hd sm hw i)
  rw [expect_add,expect_const,expect_mul_right] at h
  apply le_trans _ (h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (obs_present p sm (hw.bounded hd) i) (sq_nonneg _))).trans_eq (by unfold edgeCost; ring)))
  exact abs_le.mpr ⟨by rw [neg_le]; rw [← expect_neg]; exact expect_mono _ fun _ => neg_le_abs _,
    expect_mono _ fun _ => le_abs_self _⟩

def prediction (w : X → I → ℝ) (t : ℝ) :=
  ∑ i, payoff p w (fun x => w x i) t

theorem rate_error (hd : 0 < d) (sm : Small t b) (hw : Box w d b) :
    |gradient p w t - prediction p w t| ≤ (Fintype.card I:ℝ) * (t*edgeCost d b) := by
  rw [gradient,expect_fintype_sum,prediction,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum fun i _ => edge_error p hd sm hw i).trans_eq (by simp)

theorem prediction_mono (hd : 0 < d) (sm : Small t b) (hw : Box w d b) (hs : 0 < s)
    (hst : s ≤ t) : prediction p w s ≤ prediction p w t :=
  Finset.sum_le_sum fun i _ => payoff_mono p (fun x => hd.trans_le (hw x i).1)
    hs hst (valid sm (hw.bounded hd))

theorem sandwich (hd : 0 < d) (sm : Small t b) (hw : Box w d b) (hs : 0 < s)
    (hst : s < t) :
    (t-s)*(prediction p w s - (Fintype.card I:ℝ)*(t*edgeCost d b)) ≤
      divergence p w t - divergence p w s ∧
    divergence p w t - divergence p w s ≤
      (t-s)*(prediction p w t + (Fintype.card I:ℝ)*(t*edgeCost d b)) := by
  have hder (u : ℝ) (hu : u ∈ Set.Icc s t) :
      HasDerivAt (divergence p w) (gradient p w u) u :=
    divergence_deriv p (sm.reduce (hs.trans_le hu.1) hu.2).domain
      (valid (sm.reduce (hs.trans_le hu.1) hu.2) (hw.bounded hd))
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope _ _ hst
    (fun u h => (hder u h).continuousAt.continuousWithinAt)
    (fun u h => hder u (Set.Ioo_subset_Icc_self h))
  rw [eq_div_iff (sub_pos.mpr hst).ne',mul_comm] at he
  have hm := sm.reduce (hs.trans hu.1) hu.2.le
  have hh := (rate_error p hd hm hw).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu.2.le (cost_pos hd sm.hpos).le)
      (Nat.cast_nonneg _))
  rw [← he]
  constructor
  · exact mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp hh).1,prediction_mono p hd hm hw hs hu.1.le]) (sub_pos.mpr hst).le
  · exact mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp hh).2,prediction_mono p hd sm hw (hs.trans hu.1) hu.2.le])
      (sub_pos.mpr hst).le

end GraphKL
end Visibility
