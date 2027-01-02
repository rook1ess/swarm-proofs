module
public import Visibility.TailsBelow
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! A finite law of messages below `a` in the convex order is the law of the
conditional means of `a` given a finite label. -/

set_option linter.unusedSectionVars false

namespace Marks
open MeasureTheory Real
universe u
variable {L : Type u} [Fintype L]

/-- A measurable choice of a largest value among finitely many continuous functions. -/
theorem largest {X J : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace J] (g : J → X → ℝ) (hg : ∀ j, Continuous (g j)) (s : Finset J)
    (hs : s.Nonempty) : ∃ (σ : X → J) (F : X → ℝ), Measurable σ ∧ Continuous F ∧
      (∀ x, F x = g (σ x) x) ∧ ∀ x, ∀ j ∈ s, g j x ≤ F x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    refine ⟨fun _ => j,g j,measurable_const,hg j,fun _ => rfl,fun x i hi => ?_⟩
    rw [Finset.mem_singleton.mp hi]
  | cons j s hj _ ih =>
    obtain ⟨σ,F,hσ,hF,he,hl⟩ := ih
    refine ⟨fun x => if F x ≤ g j x then j else σ x,fun x => max (F x) (g j x),
      Measurable.ite (isClosed_le hF (hg j)).measurableSet measurable_const hσ,hF.max (hg j),
      fun x => ?_,fun x i hi => ?_⟩
    · dsimp only
      split
      · rename_i h
        exact max_eq_right h
      · rename_i h
        rw [max_eq_left (not_le.mp h).le,he]
    · rcases Finset.mem_cons.mp hi with rfl | hi
      · exact le_max_right _ _
      · exact (hl x i hi).trans (le_max_left _ _)

section coupling
variable {I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I] [DiscreteMeasurableSpace I]

/-- One coordinate of the message on the event of one label. -/
def slot (i : I) (l : L) : C(Msg L × I,ℝ) :=
  ⟨fun z => (if z.2 = i then 1 else 0)*z.1.val l,
    ((continuous_of_discreteTopology (f := fun j : I => if j = i then (1:ℝ) else 0)).comp
      continuous_snd).mul ((coord_cont l).comp continuous_fst)⟩

/-- Laws of a message and a label whose first marginal is `a`. -/
def joints (I : Type*) [Fintype I] [DecidableEq I] [TopologicalSpace I] [DiscreteTopology I]
    [MeasurableSpace I] [BorelSpace I] [DiscreteMeasurableSpace I] (a : Law L) :
    Set (ProbabilityMeasure (Msg L × I)) :=
  {p | ∀ f : C(Msg L,ℝ), ∫ z, f z.1 ∂(p : Measure (Msg L × I)) = ∫ u, f u ∂a.toMeasure}

/-- The partial means of a joint law. -/
def means (p : ProbabilityMeasure (Msg L × I)) (i : I) (l : L) : ℝ :=
  ∫ z, slot i l z ∂(p : Measure (Msg L × I))

theorem means_cont : Continuous (means (L := L) (I := I)) :=
  continuous_pi fun i => continuous_pi fun l =>
    ProbabilityMeasure.continuous_integral_continuousMap (slot i l)

theorem joints_compact (a : Law L) : IsCompact (joints I a) := by
  apply IsClosed.isCompact
  have he : joints I a = ⋂ f : C(Msg L,ℝ), {p : ProbabilityMeasure (Msg L × I) |
      ∫ z, f z.1 ∂(p : Measure (Msg L × I)) = ∫ u, f u ∂a.toMeasure} := by
    ext p
    simp only [joints,Set.mem_iInter]
    rfl
  rw [he]
  refine isClosed_iInter fun f => isClosed_eq ?_ continuous_const
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun z => f z.1,f.continuous.comp continuous_fst⟩ : C(Msg L × I,ℝ))

theorem mix_measures {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] (p q : ProbabilityMeasure X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s+t = 1) : ∃ r : ProbabilityMeasure X, ∀ f : C(X,ℝ),
      ∫ x, f x ∂(r : Measure X) = s*∫ x, f x ∂(p : Measure X)+t*∫ x, f x ∂(q : Measure X) := by
  refine ⟨⟨ENNReal.ofReal s • (p : Measure X)+ENNReal.ofReal t • (q : Measure X),⟨?_⟩⟩,fun f => ?_⟩
  · simp only [add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add hs ht,h,ENNReal.ofReal_one]
  · change ∫ x, f x ∂(ENNReal.ofReal s • (p : Measure X)+ENNReal.ofReal t • (q : Measure X)) = _
    have h₁ : Integrable f (ENNReal.ofReal s • (p : Measure X)) :=
      (compact_int f.continuous).smul_measure ENNReal.ofReal_ne_top
    have h₂ : Integrable f (ENNReal.ofReal t • (q : Measure X)) :=
      (compact_int f.continuous).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h₁ h₂,integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal hs,ENNReal.toReal_ofReal ht]
    rfl

theorem means_convex (a : Law L) : Convex ℝ (means (I := I) '' joints I a) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ s t hs ht h
  obtain ⟨r,hr⟩ := mix_measures p q hs ht h
  refine ⟨r,fun f => ?_,?_⟩
  · have h₁ := hr ⟨fun z => f z.1,f.continuous.comp continuous_fst⟩
    change ∫ z, f z.1 ∂(r : Measure (Msg L × I)) = s*∫ z, f z.1 ∂(p : Measure (Msg L × I))+
      t*∫ z, f z.1 ∂(q : Measure (Msg L × I)) at h₁
    rw [h₁,hp f,hq f,← add_mul,h,one_mul]
  · funext i l
    exact hr (slot i l)

theorem functional_eq (φ : (I → L → ℝ) →L[ℝ] ℝ) :
    ∃ c : I → L → ℝ, ∀ x : I → L → ℝ, φ x = ∑ i, ∑ l, c i l*x i l := by
  classical
  refine ⟨fun i l => φ (Pi.single i (Pi.single l 1)),fun x => ?_⟩
  have h : x = ∑ i, ∑ l, x i l • (Pi.single i (Pi.single l 1) : I → L → ℝ) := by
    funext j m
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro l _ hl
        simp [Pi.single_eq_of_ne hl.symm]
      · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun l _ => by simp [Pi.single_eq_of_ne hi.symm]
    · simp
  conv_lhs => rw [h]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- Strassen's theorem for a finite smaller law. -/
theorem exists_joint (a : Law L) (μ : FiniteLaw I) (w : I → Msg L) (h : Under μ w a) :
    ∃ p ∈ joints I a, ∀ i l, means p i l = μ.weight i*(w i).val l := by
  have hne : (Finset.univ : Finset I).Nonempty := by
    by_contra hn
    have := μ.total
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at this
    simp at this
  let T : I → L → ℝ := fun i l => μ.weight i*(w i).val l
  by_contra! hno
  have hT : T ∉ means (I := I) '' joints I a := by
    rintro ⟨p,hp,he⟩
    obtain ⟨i,l,hil⟩ := hno p hp
    exact hil (congrFun (congrFun he i) l)
  obtain ⟨φ,r,hφ,hr⟩ := geometric_hahn_banach_closed_point (means_convex a)
    ((joints_compact a).image means_cont).isClosed hT
  obtain ⟨c,hc⟩ := functional_eq φ
  obtain ⟨σ,F,hσ,hF,he,hl⟩ := largest (fun i => linearTest (c i)) (fun i => linear_cont (c i))
    Finset.univ hne
  have hs : Supported F := by
    refine ⟨hF,fun u => ⟨c (σ u),(he u).symm,fun v => hl v _ (Finset.mem_univ _)⟩⟩
  have h₁ : φ T ≤ ∫ u, F u ∂a.toMeasure := by
    refine le_trans ?_ (h F hs)
    rw [hc]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : ∑ l, c i l*T i l = μ.weight i*linearTest (c i) (w i) := by
      rw [linearTest,Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by unfold T; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hl _ _ (Finset.mem_univ _)) (μ.nonneg _)
  have hm : Measurable fun u : Msg L => (u,σ u) := measurable_id.prodMk hσ
  let p : ProbabilityMeasure (Msg L × I) :=
    ⟨a.toMeasure.map fun u => (u,σ u),inferInstance⟩
  have hi (f : C(Msg L × I,ℝ)) : ∫ z, f z ∂(p : Measure (Msg L × I)) =
      ∫ u, f (u,σ u) ∂a.toMeasure :=
    integral_map hm.aemeasurable f.continuous.aestronglyMeasurable
  have hp : p ∈ joints I a := fun f => hi ⟨fun z => f z.1,f.continuous.comp continuous_fst⟩
  have h₂ : φ (means p) = ∫ u, F u ∂a.toMeasure := by
    rw [hc]
    have e (i : I) (l : L) : Integrable (fun u : Msg L => c i l*slot i l (u,σ u)) a.toMeasure := by
      apply Integrable.const_mul
      have := (integrable_map_measure (slot i l).continuous.aestronglyMeasurable
        hm.aemeasurable).mp (compact_int (μ := (p : Measure (Msg L × I))) (slot i l).continuous)
      exact this
    have e₁ : ∑ i, ∑ l, c i l*means p i l =
        ∫ u, ∑ i, ∑ l, c i l*slot i l (u,σ u) ∂a.toMeasure := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => e i l]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun l _ => e i l]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul]
      exact congrArg _ (hi (slot i l))
    rw [e₁]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [he,Finset.sum_eq_single (σ u)]
    · exact Finset.sum_congr rfl fun l _ => by simp [slot]
    · intro i _ hi'
      exact Finset.sum_eq_zero fun l _ => by simp [slot,hi'.symm]
    · simp
  have h₃ := hφ _ ⟨p,hp,rfl⟩
  rw [h₂] at h₃
  linarith

end coupling

end Marks
end Visibility
