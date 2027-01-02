module

public import Astra.WindowOrder
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter FiniteLaw

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype I]

theorem hull_closed {f : X → I → ℝ} (hf : Continuous f) :
    IsClosed (convexHull ℝ (Set.range f)) := by

  let N := Module.finrank ℝ (I → ℝ)+1
  let combos (n : ℕ) (a : Msg (Fin n) × (Fin n → X)) : I → ℝ :=
    ∑ i, a.1.val i • f (a.2 i)
  have hc (n : ℕ) : IsClosed (Set.range (combos n)) := by
    apply IsCompact.isClosed
    apply isCompact_range
    apply continuous_finsetSum
    intro i _
    exact ((coord_cont i).comp continuous_fst).smul
      (hf.comp ((continuous_apply i).comp continuous_snd))
  have he : convexHull ℝ (Set.range f) = ⋃ n ∈ Set.Iic N, Set.range (combos n) := by
    ext y
    constructor
    · intro hy
      obtain ⟨ι,hι,z,w,hz,ha,hw,h₁,h₂⟩ := eq_pos_convex_span_of_mem_convexHull hy
      have hcard : Fintype.card ι ≤ N := ha.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) _)
      let e := (Fintype.equivFin ι).symm
      choose x hx using fun i => hz (Set.mem_range_self i)
      let b : Msg (Fin (Fintype.card ι)) := ⟨fun i => w (e i),fun i => (hw _).le,
        (Equiv.sum_comp e w).trans h₁⟩
      refine Set.mem_iUnion₂.mpr ⟨_,hcard,(b,fun i => x (e i)),?_⟩
      change (∑ i, w (e i) • f (x (e i))) = y
      simp only [hx]
      exact (Equiv.sum_comp e (fun i => w i • z i)).trans h₂
    · intro hy
      obtain ⟨n,_,⟨w,x⟩,rfl⟩ := Set.mem_iUnion₂.mp hy
      exact mem_convexHull_of_exists_fintype w.val (fun i => f (x i))
        w.property.1 w.property.2 (fun i => Set.mem_range_self _) rfl
  rw [he]
  exact (Set.finite_Iic _).isClosed_biUnion fun n _ => hc n

theorem finite_integral [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) {f : X → I → ℝ} (hf : Continuous f) :
    ∃ (Y : Type) (_ : Fintype Y) (p : FiniteLaw Y) (z : Y → X),
      ∀ i, p.expect (fun y => f (z y) i) = ∫ x, f x i ∂μ.toMeasure := by
  have hfi : Integrable f μ.toMeasure := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := (convex_convexHull ℝ (Set.range f)).integral_mem (hull_closed hf)
    (Eventually.of_forall (fun x => subset_convexHull ℝ _ (Set.mem_range_self x)))
      hfi
  obtain ⟨Y,hY,w,z,hw,h₁,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose u hu using hz
  refine ⟨Y,hY,⟨w,hw,h₁⟩,u,?_⟩
  intro i
  let P : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hi : (∫ x, f x ∂μ.toMeasure) i = ∫ x, f x i ∂μ.toMeasure :=
    (P.integral_comp_comm hfi).symm
  rw [← hi,← he,Finset.sum_apply]
  simp only [expect,hu,Pi.smul_apply,smul_eq_mul]

end Astra
