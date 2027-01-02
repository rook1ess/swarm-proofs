module
public import Visibility.RayFactor

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MonoRay
open MeasureTheory Real
variable {I : Type*} [Fintype I] {a x : I → ℝ} {s ε : ℝ} {S : Finset ℕ} {p : ℕ → ℝ}

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  (D : C(X,ℝ) →L[ℝ] ℝ) {F G : ℝ → C(X,ℝ)}

variable (g : I → ℝ) (B : I → C(X,ℝ)) (hb : ∀ i v, 0 < B i v)


variable [Nonempty I]

/-- Logarithms of a positive finite exponential sum are determined along the
entire real ray by all nonnegative integer samples of a centered functional. -/
theorem integer_extension (h₁ : D 1 = 0)
    (hn : ∀ n : ℕ, D (logRay g B hb n) = 0) (s : ℝ) :
    D (logRay g B hb s) = 0 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  let a := g j
  let d := fun i => g i-a
  have he (t : ℝ) : D (logRay g B hb t) = D (logRay d B hb t) := by
    rw [ray_translation g B hb a t,map_add,map_smul,h₁,smul_zero,zero_add]
  have hz : ∀ n : ℕ, D (logRay d B hb n) = 0 :=
    fun n => (he n).symm.trans (hn n)
  rw [he s]
  exact normalized_zero D d B hb ⟨j,sub_self _⟩
    (fun i => sub_nonpos.mpr (hj i (Finset.mem_univ _))) hz s

end MonoRay
end Visibility
