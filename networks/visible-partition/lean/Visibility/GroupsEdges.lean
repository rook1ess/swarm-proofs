module
public import Visibility.GroupsTwin
public import Visibility.GroupsSplit
public import Visibility.PredictiveKL
public import Visibility.DriftEntropy

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The derivative in the density of the relative entropy between two graph
laws with arbitrary laws of the labels. -/

namespace Split
open Real Leaf Walk Astra.Binary

/-- Comparison of relative entropies at nearby arguments. -/
theorem kl_identity (u r u' r' : ℝ) : intensityKL u r = intensityKL u u'+intensityKL u' r'+
    (u-u')*(log u'-log r')+intensityKL r' r-(u-r')*(log r-log r') := by
  unfold intensityKL
  ring

theorem kl_absorb {d b u r u' r' θ : ℝ} (hd : 0 < d) (hθ : 0 < θ) (hu : u ∈ Set.Icc d b)
    (hr : r ∈ Set.Icc d b) (hu' : u' ∈ Set.Icc d b) (hr' : r' ∈ Set.Icc d b) :
    intensityKL u r ≤ (1+6*b*θ/d)*intensityKL u' r'+
      (2+1/θ)/d*((u-u')^2+(r-r')^2) := by
  have p {x : ℝ} (h : x ∈ Set.Icc d b) : 0 < x := hd.trans_le h.1
  have h₁ : intensityKL u u' ≤ (u-u')^2/d := (KL_upper (p hu) (p hu')).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hd hu'.1)
  have h₂ : intensityKL r' r ≤ (r-r')^2/d := by
    have h := (KL_upper (p hr') (p hr)).trans
      (div_le_div_of_nonneg_left (sq_nonneg (r'-r)) hd hr.1)
    rwa [show (r'-r)^2 = (r-r')^2 by ring] at h
  have hl {x y z c : ℝ} (hx : x ∈ Set.Icc d b) (hy : y ∈ Set.Icc d b) (hc : 0 < c) :
      z*(log x-log y) ≤ (c*(x-y)^2+1/c*z^2)/(2*d) := by
    have h := log_diff hd hx.1 hy.1
    have e : 0 ≤ (c*(d*(log x-log y))-z)^2/(2*c*d) := by positivity
    have e' : (c*(d*(log x-log y))-z)^2/(2*c*d) =
        c*(d^2*(log x-log y)^2)/(2*d)-z*(log x-log y)+1/c*z^2/(2*d) := by
      field_simp
      ring
    rw [e'] at e
    have h' : d^2*(log x-log y)^2 ≤ (x-y)^2 := by
      rwa [le_div_iff₀ (by positivity),mul_comm] at h
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' hc.le)
      (show 0 ≤ 2*d by positivity)
    rw [add_div]
    linarith
  have h₃ := hl (z := u-u') hu' hr' hθ
  have h₄ := hl (z := -(u-u')) hr hr' zero_lt_one
  have h₅ := hl (z := -(u'-r')) hr hr' (one_div_pos.mpr hθ)
  have h₆ := KL_quadratic (p hu') (p hr') hu'.2 hr'.2
  have h₇ : θ/d*(u'-r')^2 ≤ 6*b*θ/d*intensityKL u' r' := by
    have := mul_le_mul_of_nonneg_left h₆ (div_pos hθ hd).le
    exact this.trans_eq (by ring)
  rw [kl_identity u r u' r']
  have e₁ : (θ*(u'-r')^2+1/θ*(u-u')^2)/(2*d)+(1*(r-r')^2+1/1*(-(u-u'))^2)/(2*d)+
      (1/θ*(r-r')^2+1/(1/θ)*(-(u'-r'))^2)/(2*d)+(u-u')^2/d+(r-r')^2/d =
      θ/d*(u'-r')^2+(3+1/θ)/(2*d)*((u-u')^2+(r-r')^2) := by
    rw [one_div_one_div]
    field_simp
    ring
  have e₂ : (3+1/θ)/(2*d) ≤ (2+1/θ)/d := by
    rw [div_le_div_iff₀ (by positivity) hd]
    have : 0 < 1/θ := by positivity
    nlinarith
  have e₃ := mul_le_mul_of_nonneg_right e₂
    (show 0 ≤ (u-u')^2+(r-r')^2 by positivity)
  linarith

theorem kl_perturb {D B u r u' r' : ℝ} (hd : 0 < D) (hu : u ∈ Set.Icc D B)
    (hr : r ∈ Set.Icc D B) (hu' : u' ∈ Set.Icc D B) (hr' : r' ∈ Set.Icc D B) :
    intensityKL u r ≤ intensityKL u' r'+2*B/D*(|u-u'|+|r-r'|) := by
  have p {x : ℝ} (h : x ∈ Set.Icc D B) : 0 < x := hd.trans_le h.1
  have hB : 0 < B := (p hu).trans_le hu.2
  have ha {x y : ℝ} (hx : x ∈ Set.Icc D B) (hy : y ∈ Set.Icc D B) : |x-y| ≤ B :=
    abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hk {x y : ℝ} (hx : x ∈ Set.Icc D B) (hy : y ∈ Set.Icc D B) :
      intensityKL x y ≤ B/D*|x-y| := by
    apply (KL_upper (p hx) (p hy)).trans
    apply (div_le_div_of_nonneg_left (sq_nonneg _) hd hy.1).trans
    rw [← sq_abs,pow_two,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (ha hx hy) (abs_nonneg _)) hd.le
  have hl {x y : ℝ} (hx : x ∈ Set.Icc D B) (hy : y ∈ Set.Icc D B) :
      |log x-log y| ≤ |x-y|/D := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [div_pow,sq_abs]
    exact log_diff hd hx.1 hy.1
  have h₃ : (u-u')*(log u'-log r') ≤ B/D*|u-u'| := by
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hl hu' hr').trans
      (div_le_div_of_nonneg_right (ha hu' hr') hd.le)) (abs_nonneg _)
  have h₄ : -((u-r')*(log r-log r')) ≤ B/D*|r-r'| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    apply (mul_le_mul (ha hu hr') (hl hr hr') (abs_nonneg _) hB.le).trans_eq
    ring
  have h₁ := hk hu hu'
  have h₂ := hk hr' hr
  rw [abs_sub_comm] at h₂
  rw [kl_identity u r u' r']
  have he : 2*B/D = B/D+B/D := by ring
  rw [he]
  linarith

section rate
set_option linter.unusedSectionVars false
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I] (p q : FiniteLaw X)
  {w v : X → I → ℝ} {t d b : ℝ}

/-- The sum over the edges of the relative entropies of the predictions. -/
def predicted (p q : FiniteLaw X) (w v : X → I → ℝ) : ℝ :=
  ∑ i, intensityKL (p.expect fun x => w x i) (q.expect fun x => v x i)

theorem near_valid (hw : ∀ x, Valid (w x) t) : ∀ᶠ s in 𝓝 t, ∀ x, Valid (w x) s := by
  apply eventually_all.mpr fun x => ?_
  apply eventually_all.mpr fun i => ?_
  have hc : ContinuousAt (fun s : ℝ => s*w x i) t := continuousAt_id.mul continuousAt_const
  exact hc.eventually (isOpen_Ioo.mem_nhds (hw x i))

theorem kl_rate (hw : ∀ x, Valid (w x) t) (hv : ∀ x, Valid (v x) t) (ht : 0 < t) :
    HasDerivAt (fun s => Pin.KL (obsLaw p w s) (obsLaw q v s))
      (dissipation Λ log (mass q v t) (mass p w t) t) t := by
  apply (deriv_kl (mass_evolves p ht hw) (mass_evolves q ht hv) (mass_pos p hw)
    (mass_pos q hv)).congr_of_eventuallyEq
  filter_upwards [near_valid hv] with s hs
  exact (Drift.kl_weights (mass_pos q hs)).symm

theorem rate_formula (sm : Small t b) (hd : 0 < d) (hw : ∀ x i, w x i ∈ Set.Icc d b)
    (hv : ∀ x i, v x i ∈ Set.Icc d b) :
    dissipation Λ log (mass q v t) (mass p w t) t =
      1/(1-t)*(obsLaw p w t).expect fun g => ∑ i, if g i then 0 else
        intensityKL (predict p w t g i) (predict q v t g i) := by
  have hw' := Drift.valid hd sm hw
  have hv' := Drift.valid hd sm hv
  have ht := sm.pos
  have hs := sub_pos.mpr sm.domain.2
  rw [dissipation,expect,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hg : g i
  · simp only [Bool.false_eq_true,↓reduceIte]
    have hP := mass_pos p hw' g
    have hQ := mass_pos q hv' g
    have hu : 0 < predict p w t g i :=
      (half_pos hd).trans_le (GraphKL.odds_range _ hd sm fun x => hw x i).1
    have hr : 0 < predict q v t g i :=
      (half_pos hd).trans_le (GraphKL.odds_range _ hd sm fun x => hv x i).1
    have hp' := mass_pos p hw' (toggle i g)
    have hq' := mass_pos q hv' (toggle i g)
    rw [Λ_remainder (div_pos hp' hq') (div_pos hP hQ),mass_odds p sm.domain hw' g i hg,
      mass_odds q sm.domain hv' g i hg,KL_ratio hu hr]
    change _ = 1/(1-t)*(mass p w t g*_)
    have he : mass p w t g*(t/(1-t))*predict p w t g i/
        (mass q v t g*(t/(1-t))*predict q v t g i)/(mass p w t g/mass q v t g) =
        predict p w t g i/predict q v t g i := by
      field_simp
    rw [he]
    field_simp
  · simp

theorem rate_bound (sm : Small t b) (hd : 0 < d) (hw : ∀ x i, w x i ∈ Set.Icc d b)
    (hv : ∀ x i, v x i ∈ Set.Icc d b) :
    dissipation Λ log (mass q v t) (mass p w t) t ≤
      (obsLaw p w t).expect (fun g => predicted (post p w t g) (post q v t g) w v)+
        Fintype.card I*(68*b^3/d)*t := by
  rw [rate_formula p q sm hd hw hv,← expect_mul_left,← expect_const (obsLaw p w t)
    (Fintype.card I*(68*b^3/d)*t),← expect_add]
  refine expect_mono _ fun g => ?_
  rw [Finset.mul_sum,predicted,mul_assoc,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb := sm.top
  have hbp := sm.hpos
  have ht := sm.pos
  have hs := sub_pos.mpr sm.domain.2
  have hh := sm.half
  have mean (r : FiniteLaw X) {f : X → I → ℝ} (hf : ∀ x i, f x i ∈ Set.Icc d b) :
      r.expect (fun x => f x i) ∈ Set.Icc d b :=
    ⟨(r.expect_const d).symm.le.trans (r.expect_mono fun x => (hf x i).1),
      (r.expect_mono fun x => (hf x i).2).trans_eq (r.expect_const b)⟩
  have hu := mean (post p w t g) hw
  have hr := mean (post q v t g) hv
  have grow {x : ℝ} (h : x ∈ Set.Icc d b) : x ∈ Set.Icc (d/2) (2*b) :=
    ⟨by linarith [h.1],by linarith [h.2]⟩
  have hk₀ : 0 ≤ intensityKL ((post p w t g).expect fun x => w x i)
      ((post q v t g).expect fun x => v x i) := KL_nonneg (hd.trans_le hu.1) (hd.trans_le hr.1)
  have bias (r : FiniteLaw X) {f : X → I → ℝ} (hf : ∀ x i, f x i ∈ Set.Icc d b) :
      |r.expect (fun x => oddsRatio t (f x i))-r.expect (fun x => f x i)| ≤ 2*t*b^2 := by
    rw [← expect_sub]
    exact abs_expect_le _ fun x => odds_bias sm (hd.trans_le (hf x i).1) (hf x i).2
  cases hg : g i
  · simp only [Bool.false_eq_true,↓reduceIte]
    have h := kl_perturb (half_pos hd) (GraphKL.odds_range (post p w t g) hd sm fun x => hw x i)
      (GraphKL.odds_range (post q v t g) hd sm fun x => hv x i) (grow hu) (grow hr)
    have h₁ := bias (post p w t g) hw
    have h₂ := bias (post q v t g) hv
    have hc : 2*(2*b)/(d/2) = 8*b/d := by field_simp; ring
    rw [hc] at h
    have h₃ : intensityKL (predict p w t g i) (predict q v t g i) ≤
        intensityKL ((post p w t g).expect fun x => w x i)
          ((post q v t g).expect fun x => v x i)+32*b^3/d*t := by
      apply h.trans
      have := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (show 0 ≤ 8*b/d by positivity)
      have e : 8*b/d*(2*t*b^2+2*t*b^2) = 32*b^3/d*t := by ring
      linarith
    have h₄ : intensityKL ((post p w t g).expect fun x => w x i)
        ((post q v t g).expect fun x => v x i) ≤ b^2/d := by
      apply (KL_upper (hd.trans_le hu.1) (hd.trans_le hr.1)).trans
      apply div_le_div₀ (sq_nonneg b) _ hd hr.1
      apply sq_le_sq' <;> linarith [hu.1,hu.2,hr.1,hr.2]
    have h₅ : 1/(1-t) ≤ 1+2*t := (div_le_iff₀ hs).mpr (by nlinarith)
    have h₆ : 0 ≤ intensityKL (predict p w t g i) (predict q v t g i) :=
      KL_nonneg ((half_pos hd).trans_le (GraphKL.odds_range _ hd sm fun x => hw x i).1)
        ((half_pos hd).trans_le (GraphKL.odds_range _ hd sm fun x => hv x i).1)
    have h₇ := mul_le_mul h₅ h₃ h₆ (by positivity)
    apply h₇.trans
    have h₈ : b^2/d ≤ b^3/d := div_le_div_of_nonneg_right (pow_le_pow_right₀ hb (by norm_num)) hd.le
    have h₉ : 0 ≤ b^3/d := by positivity
    have e₁ : 32*b^3/d = 32*(b^3/d) := by ring
    have e₂ : 68*b^3/d = 68*(b^3/d) := by ring
    rw [e₁,e₂]
    have m₁ := mul_le_mul_of_nonneg_left (h₄.trans h₈) (show 0 ≤ 2*t by positivity)
    have m₂ : t*(t*(b^3/d)) ≤ 1/2*(t*(b^3/d)) :=
      mul_le_mul_of_nonneg_right hh (mul_nonneg ht.le h₉)
    nlinarith
  · simp only [↓reduceIte,mul_zero]
    positivity

end rate

section graph
open SBM
variable {L : Type*} [Fintype L] (M N : SBM L) {n : ℕ} [NeZero n] {t d b : ℝ}

/-- Per vertex, the relative entropies of the predicted edge intensities. -/
def pairKL (P Q : FiniteLaw (Labels n L)) : ℝ :=
  1/(n:ℝ)*predicted P Q (M.weights n) (N.weights n)

theorem density_deriv (hd : 0 < d) (hm : ∀ a c, M.kernel a c ∈ Set.Icc d b)
    (hn : ∀ a c, N.kernel a c ∈ Set.Icc d b) (sm : Small (t/n) b)
    (P Q : FiniteLaw (Labels n L)) :
    ∃ s, HasDerivAt (fun r => Twin.cost (M.channel (n := n) r) (N.channel r) P Q) s t ∧
      s ≤ Twin.twin (M.channel t) (N.channel t) (pairKL M N) P Q+34*b^3/d*t := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hw : ∀ x e, M.weights n x e ∈ Set.Icc d b := fun x e => hm _ _
  have hv : ∀ x e, N.weights n x e ∈ Set.Icc d b := fun x e => hn _ _
  have h := (kl_rate P Q (Drift.valid hd sm hw) (Drift.valid hd sm hv) sm.pos).comp t
    ((hasDerivAt_id' t).div_const (n:ℝ))
  have he : (fun r => Twin.cost (M.channel (n := n) r) (N.channel r) P Q) =
      (fun s => Pin.KL (obsLaw P (M.weights n) s) (obsLaw Q (N.weights n) s)) ∘
        fun x => x/(n:ℝ) := by
    funext r
    simp only [Twin.cost,Model.channel_eq,Function.comp_apply]
    rfl
  rw [← he] at h
  refine ⟨_,h,?_⟩
  have hb := rate_bound P Q sm hd hw hv
  have hc : (Fintype.card (Edge n):ℝ) ≤ n^2/2 := by
    have := edge_sum (n := n) (fun _ _ => 1) fun _ _ => rfl
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at this
    nlinarith
  have hk : 0 ≤ 68*b^3/d*(t/n) := by
    have := sm.hpos
    have := sm.pos
    positivity
  have hf : Twin.twin (M.channel t) (N.channel t) (pairKL M N) P Q =
      1/(n:ℝ)*(obsLaw P (M.weights n) (t/n)).expect (fun g =>
        predicted (post P (M.weights n) (t/n) g) (post Q (N.weights n) (t/n) g)
          (M.weights n) (N.weights n)) := by
    rw [← expect_mul_left]
    simp only [Twin.twin,pairKL,Model.channel_eq]
    rfl
  rw [hf,mul_comm]
  have h₁ := mul_le_mul_of_nonneg_left (hb.trans (add_le_add le_rfl
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_right hc hk))))
      (show 0 ≤ 1/(n:ℝ) by positivity)
  have h₂ : 1/(n:ℝ)*((n:ℝ)^2/2*(68*b^3/d*(t/n))) = 34*b^3/d*t := by field_simp; ring
  rw [mul_add,h₂] at h₁
  exact h₁

end graph
end Split
end Visibility
