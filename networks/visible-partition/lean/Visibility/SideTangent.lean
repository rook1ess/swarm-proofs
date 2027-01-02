module
public import Visibility.SideSlope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open MeasureTheory
open scoped SBM
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L)
  {s t : ℝ} {x : M.Domain}

theorem operator_time (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s ≤ t) (x : M.Domain) :
    W.operator M hs x ≤ W.operator M ht x :=
  W.fuse_mono (M.density_order x.property hs ht h)

theorem update_eq (ht : 0 ≤ t) (hx : W.Steady M ht x) : W.update M ht x.property = x.val :=
  congrArg Subtype.val (show W.operator M ht x = x from hx)

theorem time_tangent (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) (hx : W.Steady M ht.le x) :
    W.potential M t x.val - (t-s)*M.H x.val ≤ W.potential M s x.val := by
  let a := M.coupling x.val x.val
  let g := fun u => W.psi M u x.val - u*a
  let v := fun u => M.coupling
    (W.update M (t := max u 0) (le_max_right _ _) x.property) x.val - a
  have hv (u) (hu : 0 ≤ u) : v u = M.coupling (W.update M hu x.property) x.val - a := by
    unfold v
    have he : W.update M (t := max u 0) (le_max_right _ _) x.property =
        W.update M hu x.property := by
      apply congrArg W.fuse
      apply ProbabilityMeasure.toMeasure_injective
      change M.BP (max u 0) x.val = M.BP u x.val
      rw [max_eq_left hu]
    rw [he]
  have hder (u : ℝ) (hu : 0 < u) : HasDerivAt g (v u) u := by
    rw [hv u hu.le]
    have e := (W.psi_deriv M hu x.property).sub ((hasDerivAt_id' u).mul_const a)
    rw [one_mul] at e
    exact e
  have he : -g s ≤ -g t := by
    apply Binary.slope_mono (f := fun u => -g u) (df := fun u => -v u)
      hst (fun u hu => (hder u (hs.trans_le hu.1)).neg)
    intro u hu
    have h₀ := hs.le.trans hu.1.le
    have ho : W.operator M h₀ x ≤ x := (W.operator_time M h₀ ht.le hu.2.le x).trans
      (le_of_eq hx)
    rw [hv u h₀]
    exact neg_nonneg.mpr (sub_nonpos.mpr (M.coupling_mono ho x.val))
  unfold g a at he
  rw [potential,potential,SBM.H_coupling]
  linarith

theorem steady_below (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) (hx : W.Steady M ht.le x) :
    ∃ y : M.Domain, W.Steady M hs.le y ∧
      W.potential M t x.val - (t-s)*M.H x.val ≤ W.potential M s y.val := by
  have ho : W.operator M hs.le x ≤ x := (W.operator_time M hs.le ht.le hst x).trans (le_of_eq hx)
  obtain ⟨y,hy,h⟩ := W.orbit_fixed M hs.le x (Or.inr ho)
  exact ⟨y,hy,(W.time_tangent M hs ht hst hx).trans h⟩

end Side
end Visibility
