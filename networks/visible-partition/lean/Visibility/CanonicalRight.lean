module
public import Visibility.CanonicalLeft
public import Visibility.Splits

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t s : ℝ}

/-- At higher density a maximizing fixed point is a subsolution.
The upper and lower replacements have a common tangent lower bound. -/
theorem sandwich (ht : 0 < t) {a : M.Domain} (ha : M.Maximizes t a.val) (hst : t < s) :
    ∃ x y : M.Domain, M.Fixed s x.val ∧ M.Fixed s y.val ∧
      M.F t + (s-t)*M.H a.val ≤ M.potential s y.val ∧
      M.potential s y.val ≤ M.potential s x.val ∧ x ≤ y ∧ a ≤ y ∧ M.BelowLater s x := by
  have hs := ht.trans hst
  have ho : a ≤ M.iterateBP hs.le a :=
    ((M.iter_eq_iff ht.le a).mpr ha.1).symm.le.trans (M.density_order a.property ht.le hs.le hst.le)
  obtain ⟨y,hy,hay,hv⟩ := M.ordered_ascent hs.le ho
  obtain ⟨x,hx,hxy,hv',hl⟩ := M.dominated_fixed hs hy
  have h := M.fixed_support hs ht ha.1
  rw [ha.2] at h
  exact ⟨x,y,hx,hy,h.trans hv,hv',hxy,hay,hl⟩

theorem top_comparison (ht : 0 < t) {a : M.Domain} (ha : M.Top t a.val) :
    a ≤ M.rightLaw t := by
  choose X Y h using fun s : Set.Ioi t => M.sandwich ht ha.1 s.property
  let x := fun s => if h : t < s then X ⟨s,h⟩ else a
  let y := fun s => if h : t < s then Y ⟨s,h⟩ else a
  let U := rightU t
  let b := (U.map x).lim
  let c := (U.map y).lim
  have hx : Tendsto x (U : Filter ℝ) (𝓝 b) := (U.map x).le_nhds_lim
  have hy : Tendsto y (U : Filter ℝ) (𝓝 c) := (U.map y).le_nhds_lim
  have H : ∀ᶠ s in (U : Filter ℝ),
      M.Fixed s (x s).val ∧ M.Fixed s (y s).val ∧
      M.F t + (s-t)*M.H a.val ≤ M.potential s (y s).val ∧
      M.potential s (y s).val ≤ M.potential s (x s).val ∧
      x s ≤ y s ∧ a ≤ y s ∧ M.BelowLater s (x s) := by
    filter_upwards [right_gt t] with s hs
    simp only [x,y,dite_eq_left hs]
    exact h ⟨s,hs⟩
  have hs : Tendsto id (U : Filter ℝ) (𝓝 t) := tendsto_id.mono_left (right_near _)
  have hb := M.cluster ht hs hx (M.H a.val)
    (H.mono fun _ h => ⟨h.1,h.2.2.1.trans h.2.2.2.1⟩)
  have hc := M.cluster ht hs hy (M.H a.val)
    (H.mono fun _ h => ⟨h.2.1,h.2.2.1⟩)
  have hbc := le_of_tendsto_of_tendsto hx hy (H.mono fun _ h => h.2.2.2.2.1)
  have hac := ge_of_tendsto hy (H.mono fun _ h => h.2.2.2.2.2.1)
  have hba : M.H a.val ≤ M.H b.val := by
    have hl : Tendsto (fun s => M.H (x s).val) (U : Filter ℝ) (𝓝 (M.H b.val)) :=
      M.H_cont.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hx)
    apply ge_of_tendsto hl
    filter_upwards [H,right_gt t] with s h hs'
    have he := M.F_support ht (ht.trans hs') h.1
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hs')).mp
    linarith [h.2.2.1,h.2.2.2.1]
  have hca := (M.le_topH ht.le hc).trans_eq ha.2.symm
  have heac : a = c := Subtype.ext (M.ordered_H_eq ht ha.1.1 hc.1 hac
    (le_antisymm (M.H_mono hac) hca))
  have hebc : b = c := Subtype.ext (M.ordered_H_eq ht hb.1 hc.1 hbc
    (le_antisymm (M.H_mono hbc) (hca.trans hba)))
  rw [heac,← hebc]
  apply ge_of_tendsto (M.right_limit t)
  filter_upwards [right_gt t] with u hu
  apply le_of_tendsto hx
  filter_upwards [H,right_near t (gt_mem_nhds hu)] with s h hsu
  exact h.2.2.2.2.2.2 _ hsu _ (M.candidate_spec (ht.trans hu)).1

theorem top_unique (ht : 0 < t) (μ : Law L) (hm : M.Top t μ) :
    μ = (M.rightLaw t).val := by
  have hr := M.right_top ht
  exact M.ordered_H_eq ht hm.1.1 hr.1.1 (M.top_comparison ht (a := ⟨μ,hm.1.1.1⟩) hm)
    (hm.2.trans hr.2.symm)

theorem right_unique (ht : 0 < t) : ∃! r, Coarsest (M.byBoth t) r :=
  M.current_of_unique ht (M.right_top ht) (M.top_unique ht)

theorem left_right (ht : 0 < t) : M.leftLaw t ≤ M.rightLaw t := M.left_le ht (M.right_max ht)

theorem right_left (hs : 0 < s) (hst : s < t) : M.rightLaw s ≤ M.leftLaw t := by
  apply ge_of_tendsto (M.left_limit t)
  filter_upwards [left_near t (lt_mem_nhds hst)] with u hu
  apply le_of_tendsto (M.right_limit s)
  filter_upwards [right_gt s,right_near s (gt_mem_nhds hu)] with v hv hvu
  exact M.candidate_mono (hs.trans hv) hvu

theorem left_increasing (hs : 0 < s) (hst : s < t) : M.leftLaw s ≤ M.leftLaw t :=
  (M.left_right hs).trans (M.right_left hs hst)

theorem right_increasing (hs : 0 < s) (hst : s < t) : M.rightLaw s ≤ M.rightLaw t :=
  (M.right_left hs hst).trans (M.left_right (hs.trans hst))

end SBM
end Visibility
