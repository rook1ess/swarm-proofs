module
public import Visibility.HiddenEigen

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Modes
variable {L U : Type*} [Fintype L] [Fintype U] [DecidableEq U]
  (M : SBM L) (π : Grouping L U) {t s r d B : ℝ}

variable [DecidableEq L] {e : L → ℝ} {v : L → L → ℝ}

theorem features (he : M.Equitable π) (hx : Expansion M.prior (residual M π) e v) :
    Huber.Features M.prior (fun a i => selected e v i a) := by
  refine ⟨mode_centered M π he hx,?_,?_⟩
  · intro i
    have hh := hx.orthogonal i i
    by_cases hi : e i = 0
    · simp [selected,hi]
    simpa only [selected,ite_eq_right hi,← sq,↓reduceIte] using hh.le
  intro i j hne
  by_cases hi : e i = 0
  · simp [selected,hi]
  by_cases hj : e j = 0
  · simp [selected,hj]
  simpa only [selected,ite_eq_right hi,ite_eq_right hj,ite_eq_right hne] using hx.orthogonal i j

theorem repr (hx : Expansion M.prior (residual M π) e v) (a b : L) :
    residual M π a b = ∑ i, selected e v i a*e i*selected e v i b := by
  rw [hx.reconstruct]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : e i = 0 <;> simp [selected,hi]

theorem modes_zero (ht : 0 < t) (hπ : M.Classes π (M.leftLaw t).val)
    (hx : Expansion M.prior (residual M π) e v) (i : L) :
    energy (selected e v i) (M.leftLaw t).val = 0 := by
  have h₀ := M.energy_signal π ht (M.left_max ht).1 hπ (selected e v i)
  apply le_antisymm _ (energy_nonneg _ _)
  by_contra! hh
  obtain ⟨c,hc⟩ := h₀.mp hh
  exact hc (selected_zero M π (M.classes_equitable π ht (M.left_max ht).1 hπ) hx i c)

theorem mode_bound (ht : 0 < t) (hπ : M.Classes π (M.leftLaw t).val)
    (hx : Expansion M.prior (residual M π) e v)
    (hd : 0 < d) (hu : ∀ a, M.degree a ≤ d) (i : L) : t*e i ^ 2 ≤ d := by
  by_contra! h
  have hi : e i ≠ 0 := fun h₀ => by simp [h₀] at h;linarith
  have hv : v i ≠ 0 := by
    intro he
    have hh := hx.orthogonal i i
    simp [he] at hh
  have he := M.classes_equitable π ht (M.left_max ht).1 hπ
  have hg := M.spectral_energy ht (M.left_max ht) hv (eigen_mode M π he hx i hi) hu hd h
  have hz := modes_zero M π ht hπ hx i
  rw [selected,ite_eq_right hi] at hz
  exact hg.ne' hz

end Modes

namespace SBM
variable {L U : Type*} [Fintype L] [Fintype U] [DecidableEq U]
  (M : SBM L) (π : Grouping L U) {r s t d : ℝ}

omit [Fintype U] [DecidableEq U] in
theorem stronger_partition (ht : 0 < t) (hs : t ∉ Splits M.leftRel)
    (hπ : M.Classes π (M.leftLaw t).val) :
    ∃ r : ℝ, t < r ∧ M.Classes π (M.leftLaw r).val := by
  have he : ¬ ∀ a r, 0 < a → a < t → t < r → M.leftRel a ≠ M.leftRel r :=
    fun h => hs ⟨ht,h⟩
  push Not at he
  obtain ⟨a,r,ha,hat,htr,har⟩ := he
  have heq : M.leftRel t = M.leftRel r := le_antisymm
    (le_trans (fun i j => M.left_refines a t ha hat i j) har.le)
    (fun i j => M.left_refines _ _ ht htr i j)
  refine ⟨r,htr,fun i j => ?_⟩
  change π.val i = π.val j ↔ (M.leftRel r).r i j
  rw [← heq]; exact hπ i j

open Modes in
theorem hidden_modes (hs : 0 < s) (hr : s < r) (hπ : M.Classes π (M.leftLaw r).val)
    (hd : 0 < d) (hu : ∀ a, M.degree a ≤ d) :
    ∃ (e : L → ℝ) (f : L → L → ℝ),
      Huber.Features M.prior (fun a i => f i a) ∧
      (∀ i, energy (f i) (M.rightLaw s).val = 0) ∧
      (∀ i, r*e i^2 ≤ d) ∧
      (∀ a b, Modes.residual M π a b = ∑ i, f i a*e i*f i b) := by
  classical
  have hp := hs.trans hr
  obtain ⟨e,v,hx⟩ := Modes.expand M.prior M.full _ (Modes.symmetric M π)
  have he := M.classes_equitable π hp (M.left_max hp).1 hπ
  refine ⟨e,selected e v,features M π he hx,?_,mode_bound M π hp hπ hx hd hu,Modes.repr M π hx⟩
  intro i
  exact le_antisymm ((energy_mono _ (M.right_left hs hr)).trans_eq
    (modes_zero M π hp hπ hx i)) (energy_nonneg _ _)

end SBM
end Visibility
