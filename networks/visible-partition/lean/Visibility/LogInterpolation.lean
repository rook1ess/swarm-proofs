module
public import Visibility.LogApproximation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MonoRay
open MeasureTheory Real
variable {I : Type*} [Fintype I] {a x : I → ℝ} {s ε : ℝ} {S : Finset ℕ} {p : ℕ → ℝ}

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  (D : C(X,ℝ) →L[ℝ] ℝ) {A : X → I → ℝ} {G : C(X,ℝ)} {F : ℝ → C(X,ℝ)}


variable (ha : ∀ v i, 0 ≤ A v i) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
  (hu : ∀ v, ∑ i, A v i ≤ 1/2)
  (hf : ∀ z : ℝ, 0 ≤ z → ∀ v, F z v = G v + log (1+profile (A v) x z))

include ha hx hu hf

theorem interpolation_bound (hs : 0 ≤ s) (he : 0 ≤ ε) (hp : Fits S p s ε) :
    ‖F s-∑ n ∈ S, p n • F (n:ℝ)‖ ≤ ε*(‖G‖+2) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  simp only [Real.norm_eq_abs,ContinuousMap.sub_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  have h₁ := hp.log_bound he hs (ha v) hx (hu v)
  have h₂ : |(1-∑ j ∈ S, p j)*G v| ≤ ε*‖G‖ := by
    rw [abs_mul]
    exact mul_le_mul hp.one (G.norm_coe_le_norm v) (abs_nonneg _) he
  have hn (n : ℕ) := hf n (Nat.cast_nonneg _) v
  simp only [hf s hs v,hn,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [sub_mul,one_mul] at h₂
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2])

theorem log_interpolation (hz : ∀ n : ℕ, D (F (n:ℝ)) = 0) (hs : 0 ≤ s) :
    D (F s) = 0 := by
  apply abs_nonpos_iff.mp
  apply Leaf.no_cost (c := ‖D‖*(‖G‖+2))
  intro ε hε
  obtain ⟨S,p,hp⟩ := approximate hs hε
  have hl := interpolation_bound ha hx hu hf hs hε.le hp
  have he := (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg D))
  simp only [map_sub,map_sum,map_smul,hz,smul_zero,Finset.sum_const_zero,sub_zero,Real.norm_eq_abs] at he
  exact he.trans_eq (by ring)

end MonoRay
end Visibility
