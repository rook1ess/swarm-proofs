module
public import Visibility.LeafPivot

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

variable {F : Children L (k+1) → ℝ} {J : Children L k → ℝ}


theorem factor_slots (hf : Continuous F) (hj : Continuous J) (hp : Pivot μ ν F J)
    (s : ℝ) (S : Finset (Fin (k+1))) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      g s = S.card*(∫ v, J v ∂draws (chord μ ν s) k) ∧
      ∀ z, (∫ v, F v ∂independent (patched μ ν s S z)) -
        (∫ v, F v ∂draws (chord μ ν s) (k+1)) = (clip z-clip s)*g z := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,continuous_const,by simp,fun z => ?_⟩
    have he : patched μ ν s (∅ : Finset (Fin (k+1))) z = fun _ => chord μ ν s := by
      funext i
      simp [patched,splice]
    rw [he,mul_zero]
    exact sub_self _
  | @insert i S hi ih =>
    obtain ⟨g,hg,he,h⟩ := ih
    let p := fun z => patched μ ν s S z ∘ i.succAbove
    have hc : Continuous p := continuous_pi fun j =>
      (continuous_apply _).comp (patched_cont μ ν s S)
    let G := fun z => ∫ v, J v ∂independent (p z)
    have hG : G s = ∫ v, J v ∂draws (chord μ ν s) k := by
      unfold G p
      rw [patched_diagonal]
      rfl
    refine ⟨fun z => G z+g z,(independent_cont hc hj).add hg,?_,?_⟩
    · change G s+g s = _
      rw [he,hG,Finset.card_insert_of_notMem hi,Nat.cast_succ]
      ring
    intro z
    have hh := swap_slot hf hp s z i S hi
    rw [mul_add,← h z]
    exact (sub_add_sub_cancel _ (∫ v, F v ∂independent (patched μ ν s S z)) _).symm.trans
      (congrArg (· + _) hh)

theorem product_slope (hf : Continuous F) (hj : Continuous J) (hp : Pivot μ ν F J)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => ∫ v, F v ∂draws (chord μ ν z) (k+1))
      (((k+1:ℕ):ℝ)*(∫ v, J v ∂draws (chord μ ν s) k)) s := by
  obtain ⟨g,hg,he,h⟩ := factor_slots hf hj hp s Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at he
  rw [← he]
  apply slope_of_factor hs hg
  intro z
  have hh : patched μ ν s (Finset.univ : Finset (Fin (k+1))) z = fun _ => chord μ ν z := by
    funext i
    simp [patched,splice]
  have h' := h z
  rw [hh] at h'
  exact h'

end Leaf
end Visibility
