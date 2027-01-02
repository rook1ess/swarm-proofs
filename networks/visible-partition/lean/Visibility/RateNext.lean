module
public import Visibility.RateRecurQuad
public import Visibility.RateScore
public import Visibility.RateStep
public import Visibility.EnergyDoubling

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
One step of the recursion with the limit law at the visible vertex, acting on the
coefficients, and its iterates as means over paths of visible vertices.
-/
namespace Inside
open MeasureTheory SBM Leaf Walk Visibility.Star ReplicaMetric
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L}
  {π : Grouping L C} {d b ρ K : ℝ}

/-- The coefficient as a test of the child and the visible vertex. -/
def coefPair (M : SBM L) (π : Grouping L C) (ψ : L → C(Msg L,ℝ)) (c : L) : PairTest L where
  toFun z := coef M π ψ c z.2 z.1
  continuous_toFun := by
    have h := (coef_cont (M := M) (π := π) ψ c).comp
      (continuous_swap (X := Msg L) (Y := Msg L))
    exact h

def coefPair₂ (M : SBM L) (π : Grouping L C) (φ : L → L → C(Msg L,ℝ)) (c e : L) :
    PairTest L where
  toFun z := coef₂ M π φ z.2 z.1 c e
  continuous_toFun := by
    have h := (coef₂_cont (M := M) (π := π) φ c e).comp
      (continuous_swap (X := Msg L) (Y := Msg L))
    exact h

theorem coef_vertex (ψ : L → C(Msg L,ℝ)) (c : L) (v : Msg L) :
    Continuous fun x : Msg L => coef M π ψ c x v := ((coefPair M π ψ c).curry v).continuous

theorem coef₂_vertex (φ : L → L → C(Msg L,ℝ)) (c e : L) (v : Msg L) :
    Continuous fun x : Msg L => coef₂ M π φ x v c e := ((coefPair₂ M π φ c e).curry v).continuous

/-- The coefficients after one insertion, averaged over the visible vertex. -/
def next (M : SBM L) (π : Grouping L C) (a : Law L) (ψ : L → C(Msg L,ℝ)) (c : L) :
    C(Msg L,ℝ) := partialMap (action a) (coefPair M π ψ c)

theorem next_apply (a : Law L) (ψ : L → C(Msg L,ℝ)) (c : L) (v : Msg L) :
    next M π a ψ c v = ∫ x, coef M π ψ c x v ∂a.toMeasure := rfl

def next₂ (M : SBM L) (π : Grouping L C) (a : Law L) (φ : L → L → C(Msg L,ℝ)) (c e : L) :
    C(Msg L,ℝ) := partialMap (action a) (coefPair₂ M π φ c e)

theorem next₂_apply (a : Law L) (φ : L → L → C(Msg L,ℝ)) (c e : L) (v : Msg L) :
    next₂ M π a φ c e v = ∫ x, coef₂ M π φ x v c e ∂a.toMeasure := rfl

omit [Fintype C] [DecidableEq C] in
theorem mean_soft {a : Law L} {F : PairTest L} {k : ℝ} (h : ∀ x, Soft k fun v => F (v,x)) :
    Soft k (partialMap (action a) F) := by
  have hc (v : Msg L) : Continuous fun x => F (v,x) := (F.curry v).continuous
  constructor
  · intro v
    have h₁ := norm_integral_le_of_norm_le_const (μ := a.toMeasure) (f := fun x => F (v,x))
      (C := k) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact (h x).1 v)
    have h₂ : |∫ x, F (v,x) ∂a.toMeasure| ≤ k := by simpa using h₁
    exact h₂
  · intro v w
    have h₁ := norm_integral_le_of_norm_le_const (μ := a.toMeasure)
      (f := fun x => F (v,x)-F (w,x)) (C := k*distance₁ v w)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact (h x).2 v w)
    have h₂ : |∫ x, F (v,x) ∂a.toMeasure-∫ x, F (w,x) ∂a.toMeasure| ≤ k*distance₁ v w := by
      rw [← integral_sub (compact_int (hc v)) (compact_int (hc w))]
      simpa using h₁
    exact h₂

theorem next_soft (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    (a : Law L) {ψ : L → C(Msg L,ℝ)} (h : ∀ c, Soft K (ψ c)) (c : L) :
    Soft ((2*b+4*b^2/d)*K) (next M π a ψ c) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  refine mean_soft fun x => ⟨fun v => ?_,fun v w => ?_⟩
  · apply (coef_abs (π := π) hw hK h c x v).trans
    apply mul_le_mul_of_nonneg_right _ hK
    exact le_add_of_nonneg_right (by positivity)
  · have h₁ := coef_near (π := π) hd hw hK h c x x v w
    rwa [dist_self',zero_add] at h₁

theorem next₂_soft (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    (a : Law L) {φ : L → L → C(Msg L,ℝ)} (h : ∀ c e, Soft K (φ c e)) (c e : L) :
    Soft (stepCost d b*K) (next₂ M π a φ c e) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  refine mean_soft fun x => ⟨fun v => ?_,fun v w => ?_⟩
  · apply (coef₂_abs (π := π) hd hw hK h x v c e).trans
    rw [← stepCost_eq]
    have : 0 ≤ 4*b^2*(K/d)+4*b^2*(3*b*K/d^2) := by positivity
    linarith
  · have h₁ := coef₂_near (π := π) hd hw hK h x x v w c e
    rwa [dist_self',zero_add,stepCost_eq] at h₁

theorem lin_next (he : M.Equitable π) (a : Law L) (ψ : L → C(Msg L,ℝ)) (v : Msg L) :
    lin M π (next M π a ψ) v =
      ∫ x, M.link (blur M π x) v*lin M π ψ (attach M (blur M π x) v) ∂a.toMeasure := by
  have hc (c : L) : Continuous fun x : Msg L => hide M π v.val c*coef M π ψ c x v :=
    continuous_const.mul (coef_vertex ψ c v)
  simp only [lin_child he]
  rw [integral_finsetSum _ fun c _ => compact_int (hc c)]
  rw [lin_apply]
  exact Finset.sum_congr rfl fun c _ => (integral_const_mul _ _).symm

theorem quad_next (he : M.Equitable π) (a : Law L) (φ : L → L → C(Msg L,ℝ)) (v : Msg L) :
    quad M π (next₂ M π a φ) v =
      ∫ x, M.link (blur M π x) v*quad M π φ (attach M (blur M π x) v) ∂a.toMeasure := by
  have hc (c e : L) : Continuous fun x : Msg L =>
      hide M π v.val c*hide M π v.val e*coef₂ M π φ x v c e :=
    continuous_const.mul (coef₂_vertex φ c e v)
  simp only [quad_child he]
  unfold form
  rw [integral_finsetSum _ fun c _ => compact_int (continuous_finsetSum _ fun e _ => hc c e)]
  rw [quad_apply]
  unfold form
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun e _ => compact_int (hc c e)]
  exact Finset.sum_congr rfl fun e _ => (integral_const_mul _ _).symm

/-! ### Laws on the class messages -/

/-- The law only charges messages that depend on the class. -/
def Classy (M : SBM L) (π : Grouping L C) (a : Law L) : Prop :=
  M.liftLaw π (projection π a) = a

theorem classy_of_fixed {t : ℝ} (ht : 0 < t) {a : Law L} (hf : M.Fixed t a)
    (hc : M.Classes π a) : Classy M π a :=
  M.reconstruct π ht hf fun x y h => (hc x y).mp h

theorem Classy.blurred {a : Law L} (h : Classy M π a) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ x, f (blur M π x) ∂a.toMeasure = ∫ x, f x ∂a.toMeasure := by
  have hg : Continuous fun x => f (blur M π x) := hf.comp (blur_cont M π)
  have h₁ := M.lift_integral π (projection π a) hg
  have h₂ := M.lift_integral π (projection π a) hf
  unfold Classy at h
  rw [h] at h₁ h₂
  rw [h₁,h₂]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change f (blur M π (M.liftMsg π v)) = f (M.liftMsg π v)
  unfold blur
  rw [aggregate_lift]

theorem lin_lead (he : M.Equitable π) {a : Law L} (ha : Classy M π a) (ψ : L → C(Msg L,ℝ))
    (v : Msg L) : lin M π (next M π a ψ) v =
      ∫ x, M.link x v*lin M π ψ (attach M x v) ∂a.toMeasure := by
  rw [lin_next he]
  exact ha.blurred (((childAction M (lin M π ψ)).continuous.comp
    (continuous_id.prodMk continuous_const)))

theorem quad_lead (he : M.Equitable π) {a : Law L} (ha : Classy M π a)
    (φ : L → L → C(Msg L,ℝ)) (v : Msg L) : quad M π (next₂ M π a φ) v =
      ∫ x, M.link x v*quad M π φ (attach M x v) ∂a.toMeasure := by
  rw [quad_next he]
  exact ha.blurred (((childAction M (quad M π φ)).continuous.comp
    (continuous_id.prodMk continuous_const)))

/-! ### Iterates -/

theorem path_cont {k : ℕ} (f : C(Msg L,ℝ)) (v : Msg L) :
    Continuous fun w : Children L k => Walk.weight M w v*f (send M w v) := by
  have hp : Continuous fun w : Children L k => ((w,v) : Children L k × Msg L) :=
    continuous_id.prodMk continuous_const
  exact ((weight_cont M).comp hp).mul (f.continuous.comp ((send_cont M).comp hp))

/-- One more visible vertex at the far end of a path. -/
theorem path_step {a : Law L} {f g : C(Msg L,ℝ)}
    (h : ∀ v, g v = ∫ x, M.link x v*f (attach M x v) ∂a.toMeasure) (k : ℕ) (v : Msg L) :
    ∫ w, Walk.weight M w v*f (send M w v) ∂draws a (k+1) =
      ∫ w, Walk.weight M w v*g (send M w v) ∂draws a k := by
  rw [Rate.draws_eval a (path_cont f v)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [weight_prepend,send_prepend,mul_assoc]
  rw [integral_const_mul,h]

theorem path_zero {a : Law L} (f : C(Msg L,ℝ)) (v : Msg L) :
    ∫ w : Children L 0, Walk.weight M w v*f (send M w v) ∂draws a 0 = f v := by
  simp [Walk.weight,send]

theorem lin_iterate (he : M.Equitable π) {a : Law L} (ha : Classy M π a) (k : ℕ)
    (ψ : L → C(Msg L,ℝ)) (v : Msg L) : lin M π ((next M π a)^[k] ψ) v =
      ∫ w : Children L k, Walk.weight M w v*lin M π ψ (send M w v) ∂draws a k := by
  induction k generalizing ψ with
  | zero => rw [path_zero];rfl
  | succ k ih => rw [Function.iterate_succ_apply,ih,path_step (lin_lead he ha ψ)]

theorem quad_iterate (he : M.Equitable π) {a : Law L} (ha : Classy M π a) (k : ℕ)
    (φ : L → L → C(Msg L,ℝ)) (v : Msg L) : quad M π ((next₂ M π a)^[k] φ) v =
      ∫ w : Children L k, Walk.weight M w v*quad M π φ (send M w v) ∂draws a k := by
  induction k generalizing φ with
  | zero => rw [path_zero];rfl
  | succ k ih => rw [Function.iterate_succ_apply,ih,path_step (quad_lead he ha φ)]

theorem Classy.paths {a : Law L} (h : Classy M π a) {k : ℕ} {f : Children L k → ℝ}
    (hf : Continuous f) : ∫ w, f w ∂draws a k =
      ∫ w, f (M.liftAll π w) ∂draws (projection π a) k := by
  conv_lhs => rw [← h]
  exact M.lift_all_integral π _ hf

end Inside
end Visibility
