module
public import Visibility.Enrichment

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {s h t : ℝ} {μ : Law L}

theorem added_avg (hm : M.HasPrior μ) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (f : C(Msg L,ℝ)) (hf : Supported f) (k : ℕ) :
    (∫ v, M.test s f v ∂draws μ k) ≤ ∑' j,
      pois h j * ∫ z, M.test (s+h) f z ∂draws μ (k+j) := by
  obtain ⟨b,_,hb⟩ := M.bound
  have hc := fun j => M.added_cont (k := k) μ s h f j
  have hy := fun j (v : Children L k) => M.added_bound μ hs hh hb f j v
  have hmj := (pois_geom h b).mul_right (exp (s+h)*b^k*‖f‖)
  have hu := continuous_tsum hc hmj hy
  apply (integral_mono (compact_int (M.test_cont s f.continuous)) (compact_int hu)
    (fun v => M.added_lower hm hs hh f hf v)).trans_eq
  rw [integral_series hc hmj hy]
  apply tsum_congr
  intro j
  rw [append_integral (k := k) (j := j) μ (M.test_cont (s+h) f.continuous)]
  unfold added
  rw [integral_const_mul]

/-- Extra Poisson observations improve the one-site experiment even when
the probability of seeing no child depends on the label. -/
theorem bp_increases (hm : M.HasPrior μ) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    Astra.Refines (M.updateLaw hs hm) (M.updateLaw (add_nonneg hs hh) hm) := by
  intro f hf
  let g : C(Msg L,ℝ) := ⟨f,hf.1⟩
  obtain ⟨b,_,hb⟩ := M.bound
  let a := fun k => ∫ v, M.test (s+h) g v ∂draws μ k
  have ha (k) : ‖a k‖ ≤ (exp (s+h)*‖g‖)* b^k :=
    (M.test_bound hb (add_nonneg hs hh) μ g k).trans_eq (by ring)
  have hr := poisson_superpose hs hh a ha
  have hl := (M.series hs hm hf.1).sum
  have hv := (M.series (add_nonneg hs hh) hm hf.1).sum
  change (∫ u, f u ∂M.BP s μ) ≤ ∫ u, f u ∂M.BP (s+h) μ
  rw [← hl.tsum_eq,← hv.tsum_eq]
  apply le_trans _ hr.tsum_eq.le
  exact hl.summable.tsum_le_tsum (fun k =>
    mul_le_mul_of_nonneg_left (M.added_avg hm hs hh g hf k) (pois_nonneg hs k))
    hr.summable

theorem density_order (hm : M.HasPrior μ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t) :
    Astra.Refines (M.updateLaw hs hm) (M.updateLaw ht hm) := by
  have he := M.bp_increases hm hs (sub_nonneg.mpr hst)
  simpa only [add_sub_cancel] using he

theorem from_fixed (ht : 0 ≤ t) (hs : 0 ≤ s) (hf : M.Fixed s μ) :
    M.potential t μ ≤ M.F t := by
  have he : M.updateLaw hs hf.1 = μ := ProbabilityMeasure.toMeasure_injective hf.2
  apply M.ordered_bound ht hf.1
  rcases le_total s t with h | h
  · left
    have hr := M.density_order hf.1 hs ht h
    rw [he] at hr
    exact hr
  · right
    have hr := M.density_order hf.1 ht hs h
    rw [he] at hr
    exact hr

end SBM
end Visibility
