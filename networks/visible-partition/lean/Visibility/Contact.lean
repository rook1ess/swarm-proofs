module
public import Visibility.EnvelopeDerivative

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
variable {L : Type*} [Fintype L] {μ ν : Law L}

/-- A convex function represented by a continuous choice of supporting
affine functions. Its Jensen gap for this pair of laws vanishes. -/
structure FlatTest (μ ν : Law L) where
  f : Msg L → ℝ
  T : Msg L → Msg L → ℝ
  cont : Continuous (Function.uncurry T)
  lin : ∀ z, ∃ c, T z = linearTest c
  touch : ∀ z, T z z = f z
  bound : ∀ z y, T z y ≤ f y
  eq : ∫ u, f u ∂μ.toMeasure = ∫ u, f u ∂ν.toMeasure

namespace FlatTest

theorem continuous (p : FlatTest μ ν) : Continuous p.f := by
  rw [show p.f = fun z => p.T z z from funext fun z => (p.touch z).symm]
  exact p.cont.comp (continuous_id.prodMk continuous_id)

def total {I : Type*} (s : Finset I) (p : I → FlatTest μ ν) : FlatTest μ ν where
  f u := ∑ i ∈ s, (p i).f u
  T z y := ∑ i ∈ s, (p i).T z y
  cont := continuous_finsetSum _ fun i _ => (p i).cont
  lin z := by
    choose c hc using fun i => (p i).lin z
    refine ⟨fun a => ∑ i ∈ s, c i a,?_⟩
    funext u
    simp only [hc,linearTest,Finset.sum_mul]
    exact Finset.sum_comm
  touch z := Finset.sum_congr rfl fun i _ => (p i).touch z
  bound z y := Finset.sum_le_sum fun i _ => (p i).bound _ _
  eq := by
    rw [integral_finsetSum _ (fun i _ => compact_int (p i).continuous),
      integral_finsetSum _ (fun i _ => compact_int (p i).continuous)]
    exact Finset.sum_congr rfl fun i _ => (p i).eq

theorem contact (p : FlatTest μ ν) (h : Astra.Refines μ ν)
    {y : Msg L} (hy : y ∈ ν.toMeasure.support) :
    ∃ z ∈ μ.toMeasure.support, p.T z y = p.f y := by
  let K := μ.toMeasure.support
  have hc : IsCompact K := Measure.isClosed_support.isCompact
  have hn : K.Nonempty := (Filter.Eventually.exists
    (show ∀ᵐ z ∂μ.toMeasure, z ∈ K from Measure.support_mem_ae))
  let g := fun y => sSup ((fun z => p.T z y) '' K)
  have hg : Continuous g := hc.continuous_sSup (f := fun y z => p.T z y)
    (p.cont.comp continuous_swap)
  have ht (y) : Continuous (fun z => p.T z y) :=
    p.cont.comp (continuous_id.prodMk continuous_const)
  have hex (u) : ∃ z ∈ K, p.T z u = g u :=
    (hc.image (ht u)).sSup_mem (hn.image _)
  have hmax (z) (hz : z ∈ K) (u) : p.T z u ≤ g u :=
    le_csSup (hc.image (ht u)).bddAbove ⟨z,hz,rfl⟩
  have hle (u) : g u ≤ p.f u := by
    obtain ⟨z,_,hz⟩ := hex u
    exact hz.symm.le.trans (p.bound _ _)
  have hs : Supported g := by
    refine ⟨hg,fun u => ?_⟩
    obtain ⟨z,hz,he⟩ := hex u
    obtain ⟨c,hh⟩ := p.lin z
    exact ⟨c,hh ▸ he,fun v => by rw [← hh]; exact hmax z hz v⟩
  have he : ∫ u, g u ∂μ.toMeasure = ∫ u, p.f u ∂μ.toMeasure := by
    apply integral_congr_ae
    filter_upwards [Measure.support_mem_ae (μ := μ.toMeasure)] with u hu
    exact le_antisymm (hle _) ((p.touch u).symm.le.trans (hmax u hu u))
  have hz : ∫ u, p.f u - g u ∂ν.toMeasure = 0 := by
    rw [integral_sub (compact_int p.continuous) (compact_int hg), sub_eq_zero]
    exact le_antisymm (p.eq.symm.le.trans (he.symm.le.trans (h _ hs)))
      (integral_mono (compact_int hg) (compact_int p.continuous) hle)
  have hy' := zero_on_support (p.continuous.sub hg) (fun u => sub_nonneg.mpr (hle u)) hz hy
  obtain ⟨z,hz',e⟩ := hex y
  exact ⟨z,hz',e.trans (sub_eq_zero.mp hy').symm⟩

end FlatTest

/-- A common contact works even for a test selected after the contact point.
This argument uses only the continuous-test definition of convex order. -/
theorem common_contact (h : Astra.Refines μ ν) {y : Msg L} (hy : y ∈ ν.toMeasure.support) :
    ∃ z ∈ μ.toMeasure.support, ∀ p : FlatTest μ ν, p.T z y = p.f y := by
  let s := fun p : FlatTest μ ν => {z | p.T z y = p.f y}
  have hc (p) : IsClosed (s p) := isClosed_eq
    ((FlatTest.cont p).comp (continuous_id.prodMk continuous_const)) continuous_const
  have he (I : Finset (FlatTest μ ν)) : (μ.toMeasure.support ∩ ⋂ p ∈ I, s p).Nonempty := by
    obtain ⟨z,hz,he⟩ := (FlatTest.total I id).contact h hy
    refine ⟨z,hz,Set.mem_iInter₂.mpr fun p hp => ?_⟩
    change (∑ p ∈ I, p.T z y) = ∑ p ∈ I, p.f y at he
    exact (Finset.sum_eq_sum_iff_of_le (fun p _ => p.bound z y)).mp he p hp
  obtain ⟨z,hz,hz'⟩ := Measure.isClosed_support.isCompact.inter_iInter_nonempty s hc he
  exact ⟨z,hz,Set.mem_iInter.mp hz'⟩

end Visibility
