module
public import Visibility.RateBlur
public import Visibility.MarkSum
public import Visibility.SeriesTransfer
public import Visibility.FullWitness

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Adding one child is a positive linear operator on the functions of the message of
a vertex, and the operators of different laws commute. So the effect of the hidden
parts of the children is found by replacing one child at a time, without expanding
a star.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C] (M : SBM L) (π : Grouping L C)

theorem action_cont (f : C(Msg L,ℝ)) (x : Msg L) :
    Continuous (fun v => M.link x v*f (attach M x v)) :=
  ((childAction M f).curry x).continuous

/-- One more child drawn from `ν`. -/
def grow (ν : Law L) : Module.End ℝ C(Msg L,ℝ) where
  toFun f := extra M ν f
  map_add' f g := by
    ext x
    simp only [extra_apply,ContinuousMap.add_apply,mul_add]
    exact integral_add (compact_int (action_cont M f x)) (compact_int (action_cont M g x))
  map_smul' c f := by
    ext x
    simp only [extra_apply,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)

theorem grow_apply (ν : Law L) (f : C(Msg L,ℝ)) (x : Msg L) :
    grow M ν f x = ∫ v, M.link x v*f (attach M x v) ∂ν.toMeasure := rfl

theorem link_twice (x u v : Msg L) :
    M.link x u*M.link (attach M x u) v = ∑ a, x.val a*M.field a u*M.field a v := by
  conv_lhs => rhs; rw [SBM.link]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc,link_val]

theorem link_swap (x u v : Msg L) :
    M.link x u*M.link (attach M x u) v = M.link x v*M.link (attach M x v) u := by
  rw [link_twice,link_twice]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem attach_swap (x u v : Msg L) :
    attach M (attach M x u) v = attach M (attach M x v) u := by
  have h₁ := (M.link_pos x u).ne'
  have h₂ := (M.link_pos (attach M x u) v).ne'
  have h₃ := (M.link_pos x v).ne'
  have h₄ := (M.link_pos (attach M x v) u).ne'
  apply Subtype.ext
  funext a
  have h (u v : Msg L) (h₁ : M.link x u ≠ 0) (h₂ : M.link (attach M x u) v ≠ 0) :
      (attach M (attach M x u) v).val a =
        x.val a*M.field a u*M.field a v/(M.link x u*M.link (attach M x u) v) := by
    change x.val a*M.field a u/M.link x u*M.field a v/M.link (attach M x u) v = _
    field_simp
  rw [h u v h₁ h₂,h v u h₃ h₄,link_swap M x v u]
  ring

theorem grow_comm (μ ν : Law L) : Commute (grow M μ) (grow M ν) := by
  apply LinearMap.ext
  intro f
  ext x
  change grow M μ (grow M ν f) x = grow M ν (grow M μ f) x
  let K := fun u v => M.link x u*(M.link (attach M x u) v*f (attach M (attach M x u) v))
  have hK : Continuous (Function.uncurry K) := by
    have h₁ : Continuous (fun z : Msg L × Msg L => attach M x z.1) :=
      (attach_cont M).comp (continuous_const.prodMk continuous_fst)
    have h₂ : Continuous (fun z : Msg L × Msg L => (attach M x z.1,z.2)) :=
      h₁.prodMk continuous_snd
    exact (M.link_cont.comp (continuous_const.prodMk continuous_fst)).mul
      ((M.link_cont.comp h₂).mul (f.continuous.comp ((attach_cont M).comp h₂)))
  have hs (u v : Msg L) : K u v =
      M.link x v*(M.link (attach M x v) u*f (attach M (attach M x v) u)) := by
    unfold K
    rw [attach_swap M x u v,← mul_assoc,link_swap,mul_assoc]
  have h₁ : grow M μ (grow M ν f) x = ∫ u, ∫ v, K u v ∂ν.toMeasure ∂μ.toMeasure := by
    rw [grow_apply]
    exact integral_congr_ae (Eventually.of_forall fun u => (integral_const_mul _ _).symm)
  have h₂ : grow M ν (grow M μ f) x = ∫ v, ∫ u, K u v ∂μ.toMeasure ∂ν.toMeasure := by
    rw [grow_apply]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hs]
    exact (integral_const_mul _ _).symm
  rw [h₁,h₂]
  exact integral_integral_swap (compact_int hK)

/-! ### Size bounds -/

/-- A bound that grows with the hidden part of the message. -/
def Tame (f : C(Msg L,ℝ)) (α β γ : ℝ) : Prop :=
  ∀ x, |f x| ≤ α+β*rough M π x+γ*rough M π x^2

variable {M π}

theorem Tame.add {f g : C(Msg L,ℝ)} {α β γ α' β' γ' : ℝ} (hf : Tame M π f α β γ)
    (hg : Tame M π g α' β' γ') : Tame M π (f+g) (α+α') (β+β') (γ+γ') := by
  intro x
  apply (abs_add_le (f x) (g x)).trans ((add_le_add (hf x) (hg x)).trans_eq (by ring))

theorem Tame.sub {f g : C(Msg L,ℝ)} {α β γ α' β' γ' : ℝ} (hf : Tame M π f α β γ)
    (hg : Tame M π g α' β' γ') : Tame M π (f-g) (α+α') (β+β') (γ+γ') := by
  intro x
  apply (abs_sub (f x) (g x)).trans ((add_le_add (hf x) (hg x)).trans_eq (by ring))

theorem Tame.mono {f : C(Msg L,ℝ)} {α β γ α' β' γ' : ℝ} (hf : Tame M π f α β γ)
    (h₁ : α ≤ α') (h₂ : β ≤ β') (h₃ : γ ≤ γ') : Tame M π f α' β' γ' := by
  intro x
  apply (hf x).trans
  have := mul_le_mul_of_nonneg_right h₂ (rough_nonneg M π x)
  have := mul_le_mul_of_nonneg_right h₃ (sq_nonneg (rough M π x))
  linarith

variable (M π)

/-- Mean size of the hidden part, and its mean square. -/
def inner (ν : Law L) : ℝ := ∫ u, rough M π u ∂ν.toMeasure

def inner₂ (ν : Law L) : ℝ := ∫ u, rough M π u^2 ∂ν.toMeasure

theorem inner_nonneg (ν : Law L) : 0 ≤ inner M π ν := integral_nonneg fun u => rough_nonneg M π u

theorem inner₂_nonneg (ν : Law L) : 0 ≤ inner₂ M π ν := integral_nonneg fun _ => sq_nonneg _

theorem inner_poly (ν : Law L) (a e g : ℝ) :
    ∫ u, (a+e*rough M π u+g*rough M π u^2) ∂ν.toMeasure =
      a+e*inner M π ν+g*inner₂ M π ν := by
  have hr := rough_cont M π
  have h₁ : Integrable (fun u => e*rough M π u) ν.toMeasure := compact_int (continuous_const.mul hr)
  have h₂ : Integrable (fun u => g*rough M π u^2) ν.toMeasure :=
    compact_int (continuous_const.mul (hr.pow 2))
  have h₃ : Integrable (fun u => a+e*rough M π u) ν.toMeasure :=
    compact_int (continuous_const.add (continuous_const.mul hr))
  rw [integral_add h₃ h₂,integral_add (integrable_const a) h₁,integral_const_mul,
    integral_const_mul,integral_const]
  simp [inner,inner₂]

theorem inner_sq (ν : Law L) : inner M π ν^2 ≤ inner₂ M π ν := by
  have h₁ : 0 ≤ ∫ u, (rough M π u-inner M π ν)^2 ∂ν.toMeasure := integral_nonneg fun _ => sq_nonneg _
  have he (u : Msg L) : (rough M π u-inner M π ν)^2 =
      inner M π ν^2+(-(2*inner M π ν))*rough M π u+1*rough M π u^2 := by ring
  simp only [he,inner_poly] at h₁
  linarith

theorem inner_le (ν : Law L) : inner M π ν ≤ 2 := by
  have h := integral_mono (μ := ν.toMeasure) (compact_int (rough_cont M π))
    (integrable_const (2:ℝ)) (rough_le M π)
  simpa [inner] using h

/-- The growth constant of one insertion. -/
def spread (d b : ℝ) : ℝ := 32*b*(b/d)^2

variable {M π} {d b : ℝ}

theorem ratio_one (hd : 0 < d) (hb : d ≤ b) : 1 ≤ b/d := (one_le_div hd).mpr hb

theorem spread_one (hd : 0 < d) (hb : d ≤ b) (hb' : 1 ≤ b) : 1 ≤ spread d b := by
  have h := ratio_one hd hb
  unfold spread
  nlinarith [mul_self_nonneg (b/d-1)]

theorem tame_grow (he : M.Equitable π) (hd : 0 < d) (hb : d ≤ b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) {f : C(Msg L,ℝ)} {α β γ m₁ m₂ : ℝ} {ν : Law L}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h₁ : inner M π ν ≤ m₁) (h₂ : inner₂ M π ν ≤ m₂)
    (hf : Tame M π f α β γ) :
    Tame M π (grow M ν f) (spread d b*(α+(β*m₁+γ*m₂))) (spread d b*β) (spread d b*γ) := by
  have hb₀ : 0 < b := hd.trans_le hb
  have hq := ratio_one hd hb
  have hc : 0 ≤ spread d b := by unfold spread;positivity
  have hc₁ : b ≤ spread d b := by
    unfold spread
    nlinarith [one_le_pow₀ hq (n := 2)]
  have hc₂ : b*(4*b/d) ≤ spread d b := by
    unfold spread
    rw [show b*(4*b/d) = 4*b*(b/d) by ring]
    nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ b*(b/d)),
      (by positivity : 0 ≤ b*(b/d)^2)]
  have hc₃ : b*(2*(4*b/d)^2) ≤ spread d b := by
    unfold spread
    exact le_of_eq (by ring)
  intro x
  let r := rough M π x
  have hr : 0 ≤ r := rough_nonneg M π x
  have h (v : Msg L) : |M.link x v*f (attach M x v)| ≤
      spread d b*(α+β*r+γ*r^2)+spread d b*β*rough M π v+spread d b*γ*rough M π v^2 := by
    have hl := link_box M hw x v
    have hl₀ := (M.link_pos x v).le
    have hv := rough_nonneg M π v
    have ha := rough_attach he hd hw x v
    have ha₀ := rough_nonneg M π (attach M x v)
    have ha₂ : rough M π (attach M x v)^2 ≤ 2*(4*b/d)^2*(r^2+rough M π v^2) := by
      apply (pow_le_pow_left₀ ha₀ ha 2).trans
      rw [mul_pow]
      nlinarith only [mul_nonneg (sq_nonneg (4*b/d)) (sq_nonneg (rough M π x-rough M π v))]
    rw [abs_mul,abs_of_nonneg hl₀]
    apply (mul_le_mul hl.2 (hf _) (abs_nonneg _) hb₀.le).trans
    have t₁ := mul_le_mul_of_nonneg_right hc₁ hα
    have t₂ : b*(β*rough M π (attach M x v)) ≤ spread d b*(β*(r+rough M π v)) := by
      calc
        _ ≤ b*(β*(4*b/d*(r+rough M π v))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hβ) hb₀.le
        _ = b*(4*b/d)*(β*(r+rough M π v)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc₂ (by positivity)
    have t₃ : b*(γ*rough M π (attach M x v)^2) ≤ spread d b*(γ*(r^2+rough M π v^2)) := by
      calc
        _ ≤ b*(γ*(2*(4*b/d)^2*(r^2+rough M π v^2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha₂ hγ) hb₀.le
        _ = b*(2*(4*b/d)^2)*(γ*(r^2+rough M π v^2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc₃ (by positivity)
    linarith
  have hr' := rough_cont M π
  have hi : Integrable (fun v : Msg L => spread d b*(α+β*r+γ*r^2)+
      spread d b*β*rough M π v+spread d b*γ*rough M π v^2) ν.toMeasure :=
    compact_int ((continuous_const.add (continuous_const.mul hr')).add
      (continuous_const.mul (hr'.pow 2)))
  have hh := (norm_integral_le_integral_norm (μ := ν.toMeasure)
    (fun v => M.link x v*f (attach M x v))).trans (integral_mono
      (compact_int (action_cont M f x).norm) hi h)
  rw [Real.norm_eq_abs,inner_poly] at hh
  rw [grow_apply]
  apply hh.trans
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hβ) hc
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hγ) hc
  unfold r
  linarith

/-- The law with the hidden parts of its messages removed. -/
def blurLaw (M : SBM L) (π : Grouping L C) (ν : Law L) : Law L :=
  ⟨Measure.map (blur M π) ν.toMeasure,
    ⟨by rw [Measure.map_apply (blur_cont M π).measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩

theorem blurLaw_eval (ν : Law L) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂(blurLaw M π ν).toMeasure = ∫ u, f (blur M π u) ∂ν.toMeasure :=
  integral_map (blur_cont M π).measurable.aemeasurable hf.aestronglyMeasurable

theorem inner_blur (ν : Law L) : inner M π (blurLaw M π ν) = 0 := by
  unfold inner
  rw [blurLaw_eval ν (rough_cont M π)]
  simp [rough_blur]

theorem inner₂_blur (ν : Law L) : inner₂ M π (blurLaw M π ν) = 0 := by
  unfold inner₂
  rw [blurLaw_eval ν (f := fun u => rough M π u^2) ((rough_cont M π).pow 2)]
  simp [rough_blur]

theorem grow_blur (ν : Law L) (f : C(Msg L,ℝ)) (x : Msg L) : grow M (blurLaw M π ν) f x =
    ∫ v, M.link x (blur M π v)*f (attach M x (blur M π v)) ∂ν.toMeasure :=
  blurLaw_eval ν (action_cont M f x)

end Inside
end Visibility
