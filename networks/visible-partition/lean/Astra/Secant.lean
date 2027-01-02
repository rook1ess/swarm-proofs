module

public import Astra.Quadratic

@[expose] public section
noncomputable section
namespace Astra.Binary

open FiniteLaw
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
variable {w : X → I → ℝ} {t h : ℝ}

def Bounded (w : X → I → ℝ) (h : ℝ) := ∀ x i, w x i ∈ Set.Ioc (0 : ℝ) h

omit [DecidableEq I] [Fintype I] [Fintype X] in
theorem valid (s : Small t h) (hw : Bounded w h) : ∀ x, Valid (w x) t :=
  fun x i => ⟨mul_pos s.pos (hw x i).1, (s.bound (hw x i).2).trans_lt (by norm_num)⟩

def present (i : I) (g : Obs I) : ℝ := if g i then 1 else 0

theorem present_prob {u : I → ℝ} (hv : Valid u t) (i : I) :
    (trial u t).expect (present i) = t * u i := by
  let f := fun j : I => fun b : Bool => if i = j then (if b then (1 : ℝ) else 0) else 1
  have he (g : Obs I) : present i g = ∏ j, f j (g j) := by simp [f, present]
  have hf (j : I) : (coin (t*u j)).expect (f j) = if i = j then t*u j else 1 := by
    by_cases hh : i = j
    · subst j
      simp [f, coin_mean ⟨(hv i).1.le, (hv i).2.le⟩]
    · simp [f, hh]
  rw [funext he, trial]
  rw [expect_pi_product _ f]
  simp [hf]

variable (m : FiniteLaw X)

theorem obs_present (s : Small t h) (hw : Bounded w h) (i : I) :
    (obsLaw m w t).expect (present i) ≤ t*h := by
  rw [obsLaw, output_expect]
  apply le_trans _ (m.expect_const _).le
  apply expect_mono
  intro x
  rw [kernel, present_prob (valid s hw x)]
  exact mul_le_mul_of_nonneg_left (hw x i).2 s.pos.le

def edgePower (m : FiniteLaw X) (w : X → I → ℝ) (t : ℝ) (i : I) :=
  predictionPower m w (fun x => w x i - 1) t

def power (m : FiniteLaw X) (w : X → I → ℝ) (t : ℝ) :=
  ∑ i, edgePower m w t i

theorem power_inc {u : ℝ} (s : Small t h) (hw : Bounded w h) (hu : 0 < u) (hut : u ≤ t) :
    power m w u ≤ power m w t :=
  Finset.sum_le_sum fun _ _ => power_mono m _ hu hut (valid s hw)

theorem one_edge_lower (s : Small t h) (hw : Bounded w h) (g : Obs I) (i : I) :
    (post m w t g).expect (fun x => w x i - 1)^2 ≤
      (8*h+4)*edgeRate m w t g i + 8*t*h^4 + h^2*present i g := by
  cases hg : g i
  · simpa only [edgeRate, hg, Bool.false_eq_true, ↓reduceIte, present,
      mul_zero, add_zero, predict] using
      absent_lower (post m w t g) (fun x => w x i) s (fun x => hw x i)
  · have he := (post m w t g).abs_expect_le (B := h) (f := fun x => w x i-1)
      (fun x => abs_le.mpr ⟨by linarith [s.top, (hw x i).1], by linarith [(hw x i).2]⟩)
    have ht := s.pos
    simp only [edgeRate, present, hg, ↓reduceIte, mul_zero, zero_add, mul_one]
    exact (sq_le_sq.mpr (he.trans (le_abs_self _))).trans (le_add_of_nonneg_left (by positivity))

theorem edge_lower (s : Small t h) (hw : Bounded w h) (i : I) :
    edgePower m w t i ≤ (8*h+4)*(obsLaw m w t).expect (fun g => edgeRate m w t g i)
        + t*(8*h^4+h^3) := by
  have he := (obsLaw m w t).expect_mono fun g => one_edge_lower m s hw g i
  simp only [expect_add, expect_mul_left, expect_const] at he
  apply he.trans
  linarith [mul_le_mul_of_nonneg_left (obs_present m s hw i) (sq_nonneg h)]

theorem edge_upper (s : Small t h) (hw : Bounded w h) (i : I) :
    (obsLaw m w t).expect (fun g => edgeRate m w t g i) ≤
      4 * edgePower m w t i + 16*t*h^4 := by
  unfold edgePower predictionPower
  rw [← expect_mul_left]
  apply le_trans _ ((congrArg (fun c => _ + c) ((obsLaw m w t).expect_const (16*t*h^4)))).le
  rw [← expect_add]
  apply expect_mono
  intro g
  cases hg : g i
  · simpa only [edgeRate, predict, hg, Bool.false_eq_true, ↓reduceIte] using
      absent_upper (post m w t g) (fun x => w x i) s (fun x => hw x i)
  · simp only [edgeRate, hg, ↓reduceIte]
    have := s.pos
    positivity

theorem gradient_lower (s : Small t h) (hw : Bounded w h) :
    power m w t ≤ (8*h+4)*gradient m w t + (Fintype.card I : ℝ)*t*(8*h^4+h^3) := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => edge_lower m s hw i)
  rw [gradient, expect_fintype_sum _ (fun i g => edgeRate m w t g i)]
  apply he.trans_eq
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem gradient_upper (s : Small t h) (hw : Bounded w h) :
    gradient m w t ≤ 4*power m w t + (Fintype.card I : ℝ)*(16*t*h^4) := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => edge_upper m s hw i)
  rw [gradient, expect_fintype_sum _ (fun i g => edgeRate m w t g i)]
  apply he.trans_eq
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rfl

theorem secant {u : ℝ} (s : Small t h) (hw : Bounded w h) (hu : 0 < u) (hut : u < t) :
    (t-u)*power m w u ≤ (8*h+4)*(divergence m w t - divergence m w u)
      + (t-u) * ((Fintype.card I : ℝ)*t*(8*h^4+h^3)) ∧
    divergence m w t - divergence m w u ≤
      (t-u)*(4*power m w t + (Fintype.card I : ℝ)*(16*t*h^4)) := by
  have hd (v : ℝ) (hv : v ∈ Set.Icc u t) :
      HasDerivAt (divergence m w) (gradient m w v) v :=
    divergence_deriv m (s.reduce (hu.trans_le hv.1) hv.2).domain
      (valid (s.reduce (hu.trans_le hv.1) hv.2) hw)
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope _ _ hut
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => hd v (Set.Ioo_subset_Icc_self hv))
  rw [eq_div_iff (sub_pos.mpr hut).ne'] at hc'
  have sc := s.reduce (hu.trans hc.1) hc.2.le
  have hh := s.hpos
  constructor
  · have he := (power_inc m sc hw hu hc.1.le).trans (gradient_lower m sc hw)
    rw [← hc']
    have he' : power m w u ≤ (8*h+4)*gradient m w c + (Fintype.card I : ℝ)*t*(8*h^4+h^3) :=
      he.trans (by have := sc.pos; gcongr; exact hc.2.le)
    linarith [mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hut.le)]
  · rw [← hc', mul_comm (gradient m w c)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hut.le)
    apply (gradient_upper m sc hw).trans
    gcongr
    · exact power_inc m s hw sc.pos hc.2.le
    · exact hc.2.le

end Astra.Binary
