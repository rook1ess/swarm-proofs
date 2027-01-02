module
public import Visibility.Listings

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Star
open Real Function
open scoped Classical
variable {n k : ℕ} [NeZero n]

def positions (n k : ℕ) [NeZero n] := FiniteLaw.pi (fun _ : Fin k => uniform (Fin n))

theorem mass_listings (t : ℝ) (k : ℕ) (s : Finset (Fin n)) :
    pois t k * (∑ z ∈ listings k s, (positions n k).weight z) =
      if k = s.card then exp (-t)*(t/n)^s.card else 0 := by
  have he (z) : (positions n k).weight z = ((n : ℝ)⁻¹)^k := by
    simp [positions,FiniteLaw.pi,uniform]
  simp only [he,Finset.sum_const,nsmul_eq_mul,listing_card]
  by_cases hk : k = s.card
  · subst k
    simp only [↓reduceIte,pois,div_pow,inv_pow]
    have hf : (s.card.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · simp [hk]

theorem count_lists (t : ℝ) (W : (Fin k → Fin n) → ℝ) (c : Finset (Fin n) → ℝ)
    (h : ∀ z, W z = if Injective z then c (occupied z) else 0) :
    pois t k * (positions n k).expect W =
      ∑ s, if k = s.card then exp (-t)*(t/n)^s.card*c s else 0 := by
  rw [expect,← Finset.sum_fiberwise _ occupied,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have he : (∑ z ∈ Finset.univ with occupied z = s, (positions n k).weight z * W z) =
      (∑ z ∈ listings k s, (positions n k).weight z) * c s := by
    rw [listings,Finset.sum_mul,Finset.sum_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hi : Injective z
    · by_cases hs : occupied z = s <;> simp [h,hi,hs]
    · simp [h,hi]
  rw [he,← mul_assoc,mass_listings]
  split <;> simp

theorem count_all (t : ℝ) (W : (k : ℕ) → (Fin k → Fin n) → ℝ)
    (c : Finset (Fin n) → ℝ) (h : ∀ k z, W k z = if Injective z then c (occupied z) else 0) :
    HasSum (fun k => pois t k * (positions n k).expect (W k))
      (∑ s, exp (-t)*(t/n)^s.card*c s) := by
  simp_rw [fun k => count_lists t (W k) c (h k)]
  apply hasSum_sum
  intro s _
  exact hasSum_ite_eq _ _

end Star
end Visibility
