module
public import Visibility.GainEnergy

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Spatial
open scoped SBM
variable {L : Type*} [Fintype L] {M : SBM L} {t : ℝ}

theorem Chain.tail_energy (C : Chain M) (w : ℕ) (r : Portion) (ht : 0 ≤ t)
    (hc : C.T = M.iterateBP ht ∘ M.blend r C.low) :
    M.psi t C.low.val - t*r.val*M.pair C.low C.low/2 ≤
      M.psi t (M.blend r C.low (C.tail w)).val - t*r.val*M.pair (C.tail w) (C.tail w)/2 := by
  let c := t*r.val / (2*w+1:ℝ)
  have hc' : 0 ≤ c := div_nonneg (mul_nonneg ht r.property.1) (by positivity)
  have htend : Tendsto (fun z => M.psi t (C.input w r (C.profile w) z).val - M.psi t C.low.val)
      atTop (𝓝 (M.psi t (M.blend r C.low (C.tail w)).val - M.psi t C.low.val)) :=
    ((M.psi_continuous ht).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp
        ((M.blend_cont r C.low).continuousAt.tendsto.comp (smooth_lim M w (C.tail_limit w))))).sub_const _
  have he : t*r.val*((M.pair (C.tail w) (C.tail w) - M.pair C.low C.low)/2) ≤
      M.psi t (M.blend r C.low (C.tail w)).val - M.psi t C.low.val := by
    apply nondecreasing_limit (fun z => mul_nonneg hc' (C.flow_nonneg w z)) htend
    filter_upwards [eventually_gt_atTop (w:ℤ)] with z hz
    have h := (mul_le_mul_of_nonneg_left (C.flow_bound w z hz) hc').trans
      (C.energy_site w r ht hc z hz)
    have hcz : c * (2*w+1:ℝ) = t*r.val := div_mul_cancel₀ _ (by positivity)
    rw [mul_add,← mul_assoc,hcz,mul_sub c] at h
    exact h
  linarith

def upper (ht : 0 ≤ t) (a : M.Domain) (ha : M.Maximizes t a.val) (r : Portion) : Chain M where
  low := a
  seed := M.top
  T := M.iterateBP ht ∘ M.blend r a
  mono := (M.bp_increasing ht).comp (M.blend_mono r a)
  cont := (M.bp_continuous ht).comp (M.blend_cont r a)
  init := M.le_full _
  sub := by
    rw [Function.comp_apply,M.blend_self,(M.iter_eq_iff ht _).mpr ha.1]
  sup := M.le_full _

/-- Perfect observations on a half-line cannot move the bulk above
a maximizer if part of its input is held fixed. -/
theorem upper_tail (ht : 0 < t) {a : M.Domain} (ha : M.Maximizes t a.val)
    {r : Portion} (hr : r.val < 1) (w : ℕ) : (upper ht.le a ha r).tail w = a := by
  let C := upper ht.le a ha r
  exact (M.anchored_max ht ha r hr (C.tail_bounds w).1
    (C.tail_fixed w) (C.tail_energy w r ht.le rfl)).symm

end Spatial
end Visibility
