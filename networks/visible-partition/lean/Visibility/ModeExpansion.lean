module
public import Visibility.ResidualSpectrum
public import Visibility.LocalCriterion
public import Visibility.SpectralVisibility

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Modes
open Real
variable {L U : Type*} [Fintype L] [Fintype U] {M : SBM L} {d t s : ℝ}

open Matrix Unitary in
theorem euclidean [DecidableEq L] {H : Matrix L L ℝ} (h : H.IsHermitian) :
    ∃ e : L → ℝ, ∃ v : L → L → ℝ,
      (∀ i j, ∑ a, v i a * v j a = (if i=j then 1 else 0)) ∧
      (∀ a b, H a b = ∑ i, v i a*e i*v i b) ∧
      (∀ i a, ∑ b, H a b*v i b = e i*v i a) := by
  let W := h.eigenvectorUnitary
  refine ⟨h.eigenvalues,fun i a => W.val a i,?_,?_,?_⟩
  · intro i j
    have hv := congrArg (fun A : Matrix L L ℝ => A i j) (coe_star_mul_self W)
    change (star W.val * W.val : Matrix L L ℝ) i j = (1 : Matrix L L ℝ) i j at hv
    rw [Matrix.mul_apply,Matrix.one_apply] at hv
    simpa only [Matrix.star_apply,star_trivial] using hv
  · intro a b
    have he := congrArg (fun A : Matrix L L ℝ => A a b) h.spectral_theorem
    simp only [conjStarAlgAut_apply] at he
    change H a b = (W.val * Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ h.eigenvalues) * star W.val : Matrix L L ℝ) a b at he
    rw [Matrix.mul_apply] at he
    simpa only [Matrix.mul_diagonal,Matrix.star_apply,star_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using he
  · intro i a
    have he := congrFun (h.mulVec_eigenvectorBasis i) a
    simp only [W,h.eigenvectorUnitary_apply]
    simpa only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] using he

structure Expansion [DecidableEq L] (P : FiniteLaw L) (D : L → L → ℝ)
    (e : L → ℝ) (v : L → L → ℝ) : Prop where
  orthogonal : ∀ i j, P.expect (fun a => v i a*v j a) = if i=j then 1 else 0
  reconstruct : ∀ a b, D a b = ∑ i, v i a*e i*v i b
  eigen : ∀ i a, ∑ b, P.weight b * v i b * D a b = e i*v i a

theorem expand [DecidableEq L] (P : FiniteLaw L) (hp : ∀ a, 0 < P.weight a)
    (D : L → L → ℝ) (hs : ∀ a b, D a b = D b a) :
    ∃ e v, Expansion P D e v := by
  let r := fun a => sqrt (P.weight a)
  have hr (a) : 0 < r a := sqrt_pos.mpr (hp a)
  have hr' (a) : r a ^ 2 = P.weight a := sq_sqrt (hp a).le
  let H := Matrix.of (fun a b => r a * D a b * r b)
  have hh : H.IsHermitian := by
    ext a b
    simp only [H,Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial]
    rw [hs a b];ring
  obtain ⟨e,v,ho,hv,he⟩ := euclidean hh
  refine ⟨e,fun i a => v i a / r a,⟨?_,?_,?_⟩⟩
  · intro i j
    rw [← ho]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    have hz := hr a
    rw [← hr' a];field_simp
  · intro a b
    have h₁ := hr a
    have h₂ := hr b
    apply mul_left_cancel₀ h₁.ne'
    apply mul_right_cancel₀ h₂.ne'
    rw [show r a * D a b * r b = H a b from rfl,hv,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · intro i a
    have ha := hr a
    apply mul_left_cancel₀ ha.ne'
    rw [Finset.mul_sum,show r a*(e i*(v i a/r a)) = e i*v i a by field_simp,← he]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb := hr b
    rw [← hr' b]
    simp only [H,Matrix.of_apply]
    field_simp

end Modes
end Visibility
