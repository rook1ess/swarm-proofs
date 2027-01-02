module
public import Visibility.Experiments

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

abbrev Portion := Set.Icc (0:ℝ) 1

def binary (r : Portion) : FiniteLaw Bool where
  weight b := if b then r.val else 1-r.val
  nonneg b := by cases b; exact sub_nonneg.mpr r.property.2; exact r.property.1
  total := by simp

theorem binary_eval (r : Portion) (f : Bool → ℝ) :
    (binary r).expect f = (1-r.val)*f false + r.val*f true := by
  simp [expect,binary,add_comm]

namespace SBM
variable {L I : Type*} [Fintype L] [Fintype I] (M : SBM L)

def blend (r : Portion) (a b : M.Domain) := M.pool (binary r) (fun i => if i then b else a)

theorem blend_eval (r : Portion) (a b : M.Domain) {g : Msg L → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂(M.blend r a b).val.toMeasure =
      (1-r.val) * (∫ u, g u ∂a.val.toMeasure) + r.val * ∫ u, g u ∂b.val.toMeasure := by
  rw [blend,M.pool_eval _ _ hg,binary_eval]
  rfl

theorem blend_mono (r : Portion) (a : M.Domain) : Monotone (M.blend r a) := by
  intro x y h
  apply M.pool_mono
  intro i
  cases i
  · exact le_rfl
  · exact h

theorem blend_self (r : Portion) (a : M.Domain) : M.blend r a a = a := by
  simp only [blend,ite_self, M.pool_const]

theorem blend_bounds (r : Portion) {a b : M.Domain} (h : a ≤ b) :
    a ≤ M.blend r a b ∧ M.blend r a b ≤ b := by
  refine ⟨(M.blend_self r a).symm.le.trans (M.blend_mono r a h),?_⟩
  apply le_trans _ (M.pool_const (binary r) b).le
  apply M.pool_mono
  intro i
  cases i
  · exact h
  · exact le_rfl

theorem blend_cont (r : Portion) (a : M.Domain) : Continuous (M.blend r a) := by
  apply (M.pool_cont _).comp
  apply continuous_pi
  intro i
  cases i
  · exact continuous_const
  · exact continuous_id

def pair (x y : M.Domain) := M.coupling x.val y.val

theorem pair_comm (x y : M.Domain) : M.pair x y = M.pair y x := M.coupling_comm _ _

theorem pair_mono {x y : M.Domain} (h : x ≤ y) (z : M.Domain) :
    M.pair x z ≤ M.pair y z := M.coupling_mono h _

theorem pair_mono' (x : M.Domain) {y z : M.Domain} (h : y ≤ z) :
    M.pair x y ≤ M.pair x z := by
  rw [M.pair_comm x y,M.pair_comm x z]
  exact M.pair_mono h _

theorem pair_mixed {x y a b : M.Domain} (h : x ≤ y) (ha : a ≤ b) :
    M.pair x b - M.pair x a ≤ M.pair y b - M.pair y a := M.polarize ha h

theorem pair_pool (p : FiniteLaw I) (x : I → M.Domain) (a : M.Domain) :
    M.pair a (M.pool p x) = p.expect (fun i => M.pair a (x i)) := by
  rw [M.pair_comm]
  refine (M.pool_eval p x (M.probe_cont a.val)).trans ?_
  exact expect_congr _ fun _ => M.pair_comm _ _

theorem pair_blend (r : Portion) (x a b : M.Domain) :
    M.pair x (M.blend r a b) = (1-r.val)*M.pair x a + r.val*M.pair x b := by
  rw [blend,M.pair_pool,binary_eval]
  rfl

theorem bp_increasing {t : ℝ} (ht : 0 ≤ t) : Monotone (M.iterateBP ht) :=
  fun x y h => M.bp_mono ht x.property y.property h

/-- A first-order support inequality rules out any ordered energy gain
when a nonzero fraction of the input is held at a maximizing experiment. -/
theorem anchored_max {t : ℝ} (ht : 0 < t) {a b : M.Domain}
    (ha : M.Maximizes t a.val) (r : Portion) (hr : r.val < 1) (h : a ≤ b)
    (hb : M.iterateBP ht.le (M.blend r a b) = b)
    (hp : M.psi t a.val - t*r.val*M.pair a a/2 ≤
      M.psi t (M.blend r a b).val - t*r.val*M.pair b b/2) : a = b := by
  let x := M.blend r a b
  have hx : a ≤ x ∧ x ≤ b := M.blend_bounds r h
  have he : M.updateLaw ht.le x.property = b.val := congrArg Subtype.val hb
  have hl : b ≤ M.iterateBP ht.le b := hb.symm.le.trans (M.bp_increasing ht.le hx.2)
  have hf := M.ordered_bound ht.le b.property (.inl hl)
  have hs := M.psi_support ht.le x.property b.property (.inl hx.2)
  rw [he] at hs
  have hw : M.coupling b.val x.val = (1-r.val)*M.coupling b.val a.val +
      r.val*M.coupling b.val b.val := M.pair_blend _ _ _ _
  rw [hw] at hs
  have ha' := ha.2
  change M.psi t a.val - t*r.val*M.pair a a/2 ≤ M.psi t x.val - t*r.val*M.pair b b/2 at hp
  unfold pair at hp
  simp only [potential,H_coupling] at ha' hf
  have hz : M.SquareZero a.val b.val := by
    have he' := M.polarize h h
    unfold SquareZero
    apply le_antisymm _ he'
    apply (mul_le_mul_iff_right₀ (mul_pos ht (sub_pos.mpr hr))).mp
    linarith [congrArg (fun u => t*(1-r.val)*u) (M.coupling_comm b.val a.val)]
  exact Subtype.ext (M.anchored_eq ht ha.1 x.property hx.1 hx.2 he hz)

end SBM
end Visibility
