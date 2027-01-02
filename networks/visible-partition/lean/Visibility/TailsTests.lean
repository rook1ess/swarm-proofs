module
public import Visibility.RateGoals
public import Visibility.RateStrict
public import Visibility.TailsConvex
public import Visibility.TailsBelow
public import Visibility.TailsLower

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Finitely many convex tests from above and the information about the classes from
below force the empirical posterior law to be close to the limit law. -/

set_option linter.unusedSectionVars false

namespace Inside
open MeasureTheory SBM MarkFlow Pin
open Visibility.Star (eval eval_cont)
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}
  {a μ ν : Law L}

section projection

theorem aggregate_linear (g : C → ℝ) (u : Msg L) :
    linearTest g (aggregate π u) = linearTest (fun l => g (π.val l)) u := by
  unfold linearTest aggregate
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

theorem aggregate_supported {f : Msg C → ℝ} (hf : Supported f) :
    Supported fun u : Msg L => f (aggregate π u) := by
  refine ⟨hf.1.comp (aggregate_cont π),fun u => ?_⟩
  obtain ⟨c,h₁,h₂⟩ := hf.2 (aggregate π u)
  refine ⟨fun l => c (π.val l),?_,fun v => ?_⟩
  · rw [← aggregate_linear]
    exact h₁
  · rw [← aggregate_linear]
    exact h₂ _

theorem projection_integral (μ : Law L) {f : Msg C → ℝ} (hf : Continuous f) :
    ∫ v, f v ∂(projection π μ).toMeasure = ∫ u, f (aggregate π u) ∂μ.toMeasure :=
  integral_map (aggregate_cont π).measurable.aemeasurable hf.aestronglyMeasurable

/-- The laws of the class messages keep the order. -/
theorem projection_refines (h : Astra.Refines μ ν) :
    Astra.Refines (projection π μ) (projection π ν) := by
  intro f hf
  rw [projection_integral μ hf.1,projection_integral ν hf.1]
  exact h _ (aggregate_supported hf)

theorem class_cost [Nonempty C] (u : Msg L) :
    (Side.classNoise π).cost u = (noisy : Side C C).cost (aggregate π u) := by
  have h : (Side.classNoise π).prob u = (noisy : Side C C).prob (aggregate π u) :=
    weights_ext fun c =>
      (aggregate_linear (fun e => ((noisy : Side C C).kernel e).weight c) u).symm
  unfold Side.cost
  rw [h]
  rfl

theorem class_average [Nonempty C] (μ : Law L) :
    (Side.classNoise π).average μ = (noisy : Side C C).average (projection π μ) := by
  unfold Side.average
  rw [projection_integral μ (noisy : Side C C).cost_cont]
  simp only [class_cost]

end projection

section limit

theorem order_prior (h : Astra.Refines μ ν) (hν : M.HasPrior ν) : M.HasPrior μ := by
  classical
  intro l
  have h₁ := h _ (Marks.linear_supported (Pi.single l (1:ℝ)))
  have h₂ := h _ (Marks.linear_supported (Pi.single l (-1:ℝ)))
  have e (c : ℝ) (ξ : Law L) : ∫ u, linearTest (Pi.single l c) u ∂ξ.toMeasure =
      c*∫ u, u.val l ∂ξ.toMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [linearTest,Pi.single_apply]
  rw [e,e,hν l] at h₁ h₂
  linarith

/-- Below a law on class messages there is no hidden part. -/
theorem hidden_zero [DecidableEq L] (h : Astra.Refines μ a) (ha : Classy M π a) :
    inner₂ M π μ = 0 := by
  have hz (c : L) : ∫ u, (hide M π u.val c)^2 ∂μ.toMeasure = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
    have h₁ := h _ (supported_sq (hideTest M π c))
    have h₂ : ∫ u, (linearTest (hideTest M π c) u)^2 ∂a.toMeasure = 0 := by
      refine (ha.blurred (f := fun u => (linearTest (hideTest M π c) u)^2)
        ((linear_cont _).pow 2)).symm.trans ?_
      simp only [← hide_linear,hide_msg,blur_blur,sub_self]
      simp
    simp only [hide_linear]
    exact h₁.trans_eq h₂
  have hc (c : L) : Continuous fun u : Msg L => (hide M π u.val c)^2 := by
    simp only [hide_linear]
    exact (linear_cont _).pow 2
  have hr (u : Msg L) : rough M π u^2 ≤ Fintype.card L*∑ c, (hide M π u.val c)^2 := by
    rw [← hide_rough]
    have h₁ := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset L))
      (f := fun c => |hide M π u.val c|)
    simpa only [sq_abs,Finset.card_univ] using h₁
  apply le_antisymm _ (inner₂_nonneg M π μ)
  have h₁ : inner₂ M π μ ≤ ∫ u, Fintype.card L*∑ c, (hide M π u.val c)^2 ∂μ.toMeasure :=
    integral_mono (f := fun u => rough M π u^2) (compact_int ((rough_cont M π).pow 2))
      (compact_int (continuous_const.mul (continuous_finsetSum Finset.univ fun c _ => hc c))) hr
  refine h₁.trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ fun c _ => compact_int (hc c)]
  simp [hz]

/-- No loss of information about the classes means the same law of class messages. -/
theorem visible_exact [DecidableEq L] [Nonempty C] (hp : M.HasPrior a) (ha : Classy M π a)
    (h : Astra.Refines μ a)
    (hn : (Side.classNoise π).average a ≤ (Side.classNoise π).average μ) {g : Msg L → ℝ}
    (hg : Continuous g) : ∫ u, g (blur M π u) ∂μ.toMeasure = ∫ u, g u ∂a.toMeasure := by
  have h₁ : (⟨projection π μ,M.projection_prior π (order_prior h hp)⟩ : (M.quotient π).Domain) =
      ⟨projection π a,M.projection_prior π hp⟩ :=
    Rate.noisy_strict (projection_refines h) (by
      change (noisy : Side C C).average (projection π a) ≤
        (noisy : Side C C).average (projection π μ)
      rw [← class_average,← class_average]
      exact hn)
  have h₂ : projection π μ = projection π a := congrArg Subtype.val h₁
  have hc : Continuous fun v => g (M.liftMsg π v) := hg.comp (M.lift_cont π)
  have h₃ := projection_integral (π := π) μ hc
  rw [h₂,projection_integral (π := π) a hc] at h₃
  exact h₃.symm.trans (ha.blurred hg)

/-- Finitely many tests are enough. -/
theorem tests_near [DecidableEq L] [Nonempty C] (hp : M.HasPrior a) (ha : Classy M π a)
    (G : Finset C(Msg L,ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ (R : ℕ) (f : Fin R → C(Msg L,ℝ)) (ε : ℝ), (∀ r, Supported (f r)) ∧ 0 < ε ∧
      ∀ μ : Law L, (∀ r, eval (f r) μ < eval (f r) a+2*ε) →
        (Side.classNoise π).average a-2*ε ≤ (Side.classNoise π).average μ →
          Near M π a G η μ := by
  classical
  let H := Side.classNoise π
  let q : {f : C(Msg L,ℝ) // Supported f} ⊕ Unit → Law L → ℝ :=
    Sum.elim (fun f μ => max 0 (eval f.val μ-eval f.val a))
      (fun _ μ => max 0 (H.average a-H.average μ))
  let F := fun μ : Law L =>
    (∑ g ∈ G, |∫ u, g (blur M π u) ∂μ.toMeasure-∫ u, g u ∂a.toMeasure|)+inner₂ M π μ
  have hF : Continuous F := by
    refine Continuous.add (continuous_finsetSum _ fun g _ => ?_)
      (law_cont ((rough_cont M π).pow 2))
    exact ((law_cont (g.continuous.comp (blur_cont M π))).sub continuous_const).abs
  have hc : ∀ i, Continuous (q i) := by
    rintro (f | _)
    · exact continuous_const.max ((eval_cont f.val).sub continuous_const)
    · exact continuous_const.max (continuous_const.sub (eval_cont (ReplicaMetric.costTest H)))
  have hn : ∀ i μ, 0 ≤ q i μ := by
    rintro (f | _) μ <;> exact le_max_left _ _
  obtain ⟨S,A,hA,h⟩ := compact_tests (f := F) (g := q) hF hc hn
    (fun μ hz => by
      have h₁ : Astra.Refines μ a := fun f hf => by
        have h := hz (.inl ⟨⟨f,hf.1⟩,hf⟩)
        have h' : eval ⟨f,hf.1⟩ μ-eval ⟨f,hf.1⟩ a ≤ 0 := (le_max_right _ _).trans_eq h
        exact sub_nonpos.mp h'
      have h₂ : H.average a ≤ H.average μ := by
        have h := hz (.inr ())
        have h' : H.average a-H.average μ ≤ 0 := (le_max_right _ _).trans_eq h
        exact sub_nonpos.mp h'
      have h₃ : F μ = 0 := by
        unfold F
        rw [hidden_zero h₁ ha,add_zero]
        refine Finset.sum_eq_zero fun g _ => ?_
        rw [visible_exact hp ha h₁ h₂ g.continuous,sub_self,abs_zero]
      exact h₃.le) (half_pos hη)
  let ε := η/(4*(A*(S.card+1)))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨S.card,fun r => (S.equivFin.symm r).val.elim (fun f => f.val) fun _ => 0,ε,
    fun r => ?_,hε,fun μ h₁ h₂ => ?_⟩
  · dsimp only
    cases (S.equivFin.symm r).val with
    | inl f => exact f.property
    | inr _ =>
      refine ⟨continuous_const,fun _ => ⟨fun _ => 0,?_,fun _ => ?_⟩⟩
      · simp [linearTest]
      · simp [linearTest]
  · have hq (i) (hi : i ∈ S) : q i μ ≤ 2*ε := by
      cases i with
      | inl f =>
        have h₃ := h₁ (S.equivFin ⟨.inl f,hi⟩)
        dsimp only at h₃
        rw [Equiv.symm_apply_apply] at h₃
        exact max_le (by positivity) (by
          change eval f.val μ < eval f.val a+2*ε at h₃
          linarith)
      | inr _ => exact max_le (by positivity) (by linarith)
    have h₃ : F μ ≤ η := by
      refine (h μ).trans ?_
      have h₄ := Finset.sum_le_card_nsmul S (fun i => q i μ) (2*ε) hq
      rw [nsmul_eq_mul] at h₄
      have h₅ := mul_le_mul_of_nonneg_left h₄ hA.le
      have h₆ : A*((S.card:ℝ)*(2*ε)) ≤ η/2 := by
        have e : η/2 = A*(((S.card:ℝ)+1)*(2*ε)) := by unfold ε; field_simp; ring
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hA.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      linarith
    have h₄ := inner₂_nonneg M π μ
    have h₅ (g) (hg : g ∈ G) :
        |∫ u, g (blur M π u) ∂μ.toMeasure-∫ u, g u ∂a.toMeasure| ≤
          ∑ g ∈ G, |∫ u, g (blur M π u) ∂μ.toMeasure-∫ u, g u ∂a.toMeasure| :=
      Finset.single_le_sum (f := fun g : C(Msg L,ℝ) =>
        |∫ u, g (blur M π u) ∂μ.toMeasure-∫ u, g u ∂a.toMeasure|) (fun _ _ => abs_nonneg _) hg
    have h₆ : 0 ≤ ∑ g ∈ G, |∫ u, g (blur M π u) ∂μ.toMeasure-∫ u, g u ∂a.toMeasure| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold F at h₃
    exact ⟨fun g hg => by linarith [h₅ g hg],by linarith⟩

end limit

end Inside
end Visibility
