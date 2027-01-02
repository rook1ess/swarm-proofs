module
public import Visibility.OldShift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

theorem compact_tests {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} {g : I → X → ℝ}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i)) (hn : ∀ i x, 0 ≤ g i x)
    (hz : ∀ x, (∀ i, g i x = 0) → f x ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset I, ∃ C : ℝ, 0 < C ∧ ∀ x, f x ≤ ε + C * ∑ i ∈ s, g i x := by
  classical
  let T := {x | ε ≤ f x}
  let U := fun i => {x | 0 < g i x}
  have hk : IsCompact T := (isClosed_le continuous_const hf).isCompact
  have ho : ∀ i, IsOpen (U i) := fun i => isOpen_lt continuous_const (hg i)
  have hc : T ⊆ ⋃ i, U i := by
    intro x hx
    by_contra h
    have hz' : ∀ i, g i x = 0 := fun i => le_antisymm (not_lt.mp fun hh =>
      h (Set.mem_iUnion.mpr ⟨i,hh⟩)) (hn _ _)
    exact hε.not_ge (le_trans hx (hz x hz'))
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho hc
  let u := fun x => ∑ i ∈ s, g i x
  have hu : Continuous u := continuous_finsetSum _ fun i _ => hg i
  have hu' (x) : 0 ≤ u x := Finset.sum_nonneg fun i _ => hn i x
  have hp (x) (hx : x ∈ T) : 0 < u x := by
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact lt_of_lt_of_le (show 0 < g i x from h)
      (Finset.single_le_sum (f := fun i => g i x) (fun i _ => hn i x) hi)
  obtain ⟨C,hC,h⟩ := compact_penalty (show IsClosed T from isClosed_le continuous_const hf)
    hf hu (fun x _ => hu' x) (fun x hx he => ((hp x hx).ne he.symm).elim) hε
  refine ⟨s,C,hC,fun x => ?_⟩
  by_cases hx : ε ≤ f x
  · exact h x hx
  · exact (not_le.mp hx).le.trans (le_add_of_nonneg_right (mul_nonneg hC.le (hu' x)))

namespace Star
open MeasureTheory
variable {L : Type*} [Fintype L]

def eval (f : C(Msg L,ℝ)) (μ : Law L) := ∫ u, f u ∂μ.toMeasure

theorem eval_cont (f : C(Msg L,ℝ)) : Continuous (eval f) := law_cont f.continuous

theorem ext_law {μ ν : Law L} (h : ∀ f : C(Msg L,ℝ), eval f μ = eval f ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact h ⟨f,f.continuous⟩

theorem law_penalty {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {F : Z × Law L → ℝ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset C(Msg L,ℝ), ∃ B : ℝ, 0 < B ∧
      ∀ z μ ν, |F (z,μ)-F (z,ν)| ≤ ε+B*∑ f ∈ s, |eval f μ - eval f ν| := by
  let g := fun (f : C(Msg L,ℝ)) (x : (Z × Law L) × Law L) => |eval f x.1.2 - eval f x.2|
  have hg (f) : Continuous (g f) :=
    (((eval_cont f).comp (continuous_snd.comp continuous_fst)).sub ((eval_cont f).comp continuous_snd)).abs
  have he (x) (h : ∀ f, g f x = 0) : |F x.1 - F (x.1.1,x.2)| ≤ 0 := by
    have h' : x.1.2 = x.2 := ext_law fun f => sub_eq_zero.mp (abs_eq_zero.mp (h f))
    rw [← h']; simp
  obtain ⟨s,B,hB,h⟩ := compact_tests (g := g)
    ((hF.comp continuous_fst).sub (hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).abs hg
    (fun _ _ => abs_nonneg _) he hε
  exact ⟨s,B,hB,fun z μ ν => h ((z,μ),ν)⟩

end Star
end Visibility
