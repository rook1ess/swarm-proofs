module
public import Visibility.NearOptimal

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

/-- A finite nonempty family of affine functions on the simplex. -/
structure Planes (L : Type*) where
  size : ℕ
  coeff : Fin (size+1) → L → ℝ

namespace Planes
variable {L : Type*} [Fintype L] (P : Planes L)

def up (b : ℝ) : Menu L (Fin (P.size+1)) where
  reward := P.coeff
  utility x := max (x-b) 0
  mono _ _ h := max_le_max (sub_le_sub_right h b) le_rfl
  lip x y := by
    simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x-b) (y-b) 0

def down (b : ℝ) : Menu L (Fin (P.size+1)) where
  reward := P.coeff
  utility x := min (x-b) 0
  mono _ _ h := min_le_min (sub_le_sub_right h b) le_rfl
  lip x y := by
    apply (abs_min_sub_min_le_max (x-b) 0 (y-b) 0).trans
    rw [sub_sub_sub_cancel_right,sub_self,abs_zero]
    exact max_le le_rfl (abs_nonneg _)

def peak := (P.up 0).best
def mean (μ : Law L) := ∫ u, P.peak u ∂μ.toMeasure

theorem approx (v : Msg L) {f : Msg L → ℝ} (hf : Supported f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Planes L, ∀ u, P.peak u ≤ f u ∧ f u ≤ P.peak u + ε := by
  classical
  choose c hc hu using hf.2
  let U := fun w => {u | f u < linearTest (c w) u + ε}
  have ho : ∀ w, IsOpen (U w) := fun w =>
    isOpen_lt hf.1 ((linear_cont _).add continuous_const)
  have hcov : Set.univ ⊆ ⋃ w, U w := by
    intro u _
    exact Set.mem_iUnion.mpr ⟨u,by change f u < linearTest (c u) u + ε; rw [hc]; linarith⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  obtain ⟨w,hw,_⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ v))
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨w,hw⟩
  let e := Fintype.equivFinOfCardEq (α := ↥S)
    (show Fintype.card ↥S = S.card-1+1 by rw [Fintype.card_coe]; omega)
  let P : Planes L := ⟨S.card-1,fun i => c (e.symm i).val⟩
  refine ⟨P,fun u => ⟨?_,?_⟩⟩
  · obtain ⟨i,hi⟩ := (P.up 0).best_eq u
    unfold peak
    rw [hi]
    exact hu _ _
  · obtain ⟨a,ha,hh⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ u))
    have h : linearTest (c a) u ≤ P.peak u := by
      have he := (P.up 0).best_le (e ⟨a,ha⟩) u
      change linearTest (c (e.symm (e ⟨a,ha⟩)).val) u ≤ P.peak u at he
      rwa [e.symm_apply_apply] at he
    exact (le_of_lt (show f u < linearTest (c a) u + ε from hh)).trans (add_le_add h le_rfl)

theorem refines (v : Msg L) {μ ν : Law L} (h : ∀ P : Planes L, P.mean μ ≤ P.mean ν) :
    Astra.Refines μ ν := by
  intro f hf
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P,hP⟩ := approx v hf hε
  have hc : Continuous P.peak := (P.up 0).best_cont
  have hu : (∫ u, f u ∂μ.toMeasure) ≤ P.mean μ + ε := by
    apply (integral_mono (compact_int hf.1)
      ((compact_int hc).add (integrable_const ε)) (fun u => (hP u).2)).trans_eq
    simp only [Pi.add_apply]
    rw [integral_add (compact_int hc) (integrable_const ε)]
    simp [mean]
  have hv : P.mean ν ≤ ∫ u, f u ∂ν.toMeasure :=
    integral_mono (compact_int hc) (compact_int hf.1) (fun u => (hP u).1)
  exact hu.trans (add_le_add ((h P).trans hv) le_rfl)

end Planes
end Visibility
