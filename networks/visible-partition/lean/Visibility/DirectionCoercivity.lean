module
public import Visibility.DirectionCover

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {I : Type*} [TopologicalSpace I] [CompactSpace I] (T : I × I → ℝ)


def Dominates {I : Type*} (T : I × I → ℝ) (A : Set I) (F : I → ℝ) (E Y : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ (J : Finset I) (f : I → I) (c : I → ℝ),
    (∀ j, 0 < c j) → (∀ j ∈ J, f j ∈ A) →
    (∀ i ∈ A, 1 ≤ δ⁻¹*F i + ∑ j ∈ J, c j*T (f j,i)) →
    E ≤ δ⁻¹*Y + ∑ j ∈ J, c j*F (f j)

theorem cover_square (hc : Continuous T) (hi : ∀ i, 0 < T (i,i))
    (hn : ∀ p, 0 ≤ T p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Set I) (F : I → ℝ) (E Y : ℝ), 0 ≤ E → 0 ≤ Y →
      (∀ i ∈ A, 0 ≤ F i) → Dominates T A F E Y → E^2 ≤ C*Y := by
  obtain ⟨K,hK,h⟩ := threshold_cover T hc hi hn
  refine ⟨4*K,by positivity,?_⟩
  intro A F E Y hE hY hF hd
  rcases hE.eq_or_lt with h0|hp
  · rw [← h0,zero_pow (by norm_num)]
    positivity
  let δ := E/(2*K)
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨J,f,c,hc',hf,hb,ha⟩ := h A F hF δ hδ
  have he := (hd δ hδ J f c hc' hf ha).trans (add_le_add le_rfl hb)
  have hl : K*δ = E/2 := by unfold δ;field_simp
  have hu : δ*(E/2) ≤ Y :=
    (le_inv_mul_iff₀ hδ).mp (by linarith only [he,hl])
  unfold δ at hu
  field_simp at hu
  linarith only [hu]

end Ordered
end Visibility
