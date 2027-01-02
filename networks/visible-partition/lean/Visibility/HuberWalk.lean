module
public import Visibility.HuberStep

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Huber
open Real
variable {I X : Type*} [Fintype I] [Fintype X] {R A B D t h ε : ℝ}

variable {J : Type*} [DecidableEq J] [Fintype J] {P : FiniteLaw X} {F : X → I → ℝ}

def walk (F : X → I → ℝ) (S : Finset J) (x : J → X) := ∑ j ∈ S, F (x j)

omit [Fintype J] [Fintype I] [Fintype X] in
theorem walk_update (S : Finset J) {i : J} (hi : i ∉ S) (x : J → X) (y : X) :
    walk F (insert i S) (Function.update x i y) = walk F S x + F y := by
  rw [walk,Finset.sum_insert hi,Function.update_self,add_comm,walk]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]

theorem walk_bound (hf : Features P F) (hB : 1 < B) (hR : 0 ≤ R)
    (hh : 0 < h) (hD : 0 < D) (hc : R*D ≤ h*min 1 (B-1))
    (hd : ∀ x, (∑ i, |F x i|) ≤ D ∧ normSq (F x) ≤ D)
    (S : Finset J) (ht : B*S.card+h ≤ t) :
    (pi fun _ : J => P).expect (fun x => exp (cost R (walk F S x)/(2*t))) ≤
      exp (S.card * (D/(2*h))) := by
  induction S using Finset.induction_on generalizing t with
  | empty => simp [walk,cost_zero hR]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_succ] at ht ⊢
    have hb := zero_lt_one.trans hB
    have hu : B*S.card + h ≤ t-B := by linarith
    have hx : B < t := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    have hv : h ≤ t := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    have hc' := hc.trans (mul_le_mul_of_nonneg_right hv (le_min zero_le_one (by linarith)))
    have hs (x : J → X) :
        average (fun _ => P) i (fun y => exp (cost R (walk F (insert i S) y)/(2*t))) x ≤
        exp (cost R (walk F S x)/(2*(t-B))) * exp (D/(2*h)) := by
      unfold average
      simp only [walk_update S hi]
      apply (step hf hB hx hR hc' hd (walk F S x)).trans
      rw [← exp_add,exp_le_exp]
      exact add_le_add le_rfl (div_le_div_of_nonneg_left hD.le (by positivity)
        (mul_le_mul_of_nonneg_left hv two_pos.le))
    rw [← average_invariant (fun _ => P) i]
    apply (expect_mono _ hs).trans
    rw [expect_mul_right]
    exact (mul_le_mul_of_nonneg_right (ih hu) (exp_pos _).le).trans_eq (by
      rw [← exp_add,add_mul,one_mul])

theorem uniform_bound (hf : Features P F) (hA : 1 < A) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 0 < (n:ℝ) →
      (pi fun _ : Fin n => P).expect (fun x =>
        exp (cost (δ*n) (walk F Finset.univ x)/(2*(A*n)))) ≤ C := by
  obtain ⟨D,hD,hd⟩ := size_bound F
  obtain ⟨B,hB,hba⟩ := exists_between hA
  let ε := min 1 (B-1)
  have he : 0 < ε := lt_min zero_lt_one (by linarith)
  have hg := sub_pos.mpr hba
  refine ⟨(A-B)*ε/D, exp (D/(2*(A-B))),by positivity,exp_pos _,?_⟩
  intro n hn
  have hc : (A-B)*ε/D * n * D ≤ ((A-B)*n)*min 1 (B-1) :=
    le_of_eq (by unfold ε;field_simp)
  have ht : B*(Finset.univ : Finset (Fin n)).card + (A-B)*n ≤ A*n := by
    rw [Finset.card_univ,Fintype.card_fin]; exact le_of_eq (by ring)
  apply (walk_bound hf hB (by positivity) (mul_pos hg hn) hD hc hd _ ht).trans_eq
  rw [Finset.card_univ,Fintype.card_fin]
  congr 1
  field_simp

end Huber
end Visibility
