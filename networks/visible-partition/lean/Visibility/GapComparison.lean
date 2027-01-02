module
public import Visibility.TangentGap

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}


variable {I : Type*} (T : I × I → ℝ) (A : Set I) (D : Dual L)
  {P : I → C(Msg L,ℝ)} {B : I → Msg L → Msg L → ℝ}

theorem dominated_of_points (hp : Positive D) (hf : Expansion f R) (hg : Expansion g S)
    (hP : ∀ j, Expansion (P j) (B j))
    (hn : ∀ z u, 0 ≤ R z u) (hs : ∀ z u, 0 ≤ S z u) (hb : ∀ j z u, 0 ≤ B j z u)
    (hl : ∀ z u, 0 < R z u → ∃ i ∈ A, R z u*D (P i) ≤ S z u ∧
      ∀ j ∈ A, R z u*T (j,i) ≤ B j z u) :
    Dominates T A (fun i => D (P i)) (D f) (D g) := by
  intro δ hδ J k c hc hk he
  have hh : Expansion (∑ j ∈ J, c j • P (k j)) (fun z u => ∑ j ∈ J, c j*B (k j) z u) :=
    Expansion.sum J (fun j _ => (hP (k j)).scale (c j))
  have hu : D f ≤ D (δ⁻¹ • g + ∑ j ∈ J, c j • P (k j)) := by
    apply hf.compare ((hg.scale δ⁻¹).plus hh) hp
    intro z u
    rcases (hn z u).eq_or_lt with h|h
    · rw [← h]
      exact add_nonneg (mul_nonneg (inv_pos.mpr hδ).le (hs z u))
        (Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (hb _ _ _))
    obtain ⟨i,hi,hg',hp'⟩ := hl z u h
    have ht := mul_le_mul_of_nonneg_left (he i hi) h.le
    rw [mul_one,mul_add,mul_left_comm _ δ⁻¹,Finset.mul_sum] at ht
    apply ht.trans
    exact add_le_add (mul_le_mul_of_nonneg_left hg' (inv_pos.mpr hδ).le)
      (Finset.sum_le_sum fun j hj => by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hp' _ (hk j hj)) (hc j).le)
  simpa only [map_add,map_sum,map_smul,smul_eq_mul] using hu

theorem gap_square_control [TopologicalSpace I] [CompactSpace I]
    (hc : Continuous T) (hi : ∀ i, 0 < T (i,i)) (hn : ∀ p, 0 ≤ T p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Set I) (D : Dual L), Positive D →
    ∀ (f g : C(Msg L,ℝ)) (R S : Msg L → Msg L → ℝ)
      (P : I → C(Msg L,ℝ)) (B : I → Msg L → Msg L → ℝ),
    Expansion f R → Expansion g S → (∀ j, Expansion (P j) (B j)) →
    (∀ z u, 0 ≤ R z u) → (∀ z u, 0 ≤ S z u) → (∀ j z u, 0 ≤ B j z u) →
    (∀ z u, 0 < R z u → ∃ i ∈ A, R z u*D (P i) ≤ S z u ∧
      ∀ j ∈ A, R z u*T (j,i) ≤ B j z u) → D f ^ 2 ≤ K*D g := by
  obtain ⟨K,hK,h⟩ := cover_square T hc hi hn
  refine ⟨K,hK,?_⟩
  intro A D hp f g R S P B hf hg hP hr hs hb hl
  exact h A (fun i => D (P i)) (D f) (D g) (hp _ (hf.support hr))
    (hp _ (hg.support hs)) (fun j _ => hp _ ((hP j).support (hb j)))
    (dominated_of_points T A D hp hf hg hP hr hs hb hl)

end Ordered
end Visibility
