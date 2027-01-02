module
public import Visibility.Repeat

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Astra.Binary MeasureTheory
variable {L : Type*} [Fintype L] {Y Z : Type} [Fintype Y] [Fintype Z]
    (W : Side L Y) (U : Side L Z) {b t η : ℝ} (M : SBM L)
    (se : Small η b) (hu : ∀ a i, M.kernel a i ≤ b)

theorem bit_upper (v u : Msg L) : (bit M se hu v).cost u ≤ 2*η*(b+1)^2 := by
  have hp := M.link_pos v u
  have he : Λ (M.link v u) ≤ (b+1)^2 :=
    (Λ_upper hp).trans (sq_le_sq.mpr ((abs_le.mpr
      ⟨by linarith [M.link_bound hu v u],by linarith [M.link_bound hu v u]⟩).trans
      (le_abs_self _)))
  have hh := (bit_range M se hu u v).2
  have hη : 2*η^2 ≤ η := by nlinarith [se.pos,se.half]
  linarith [mul_le_mul_of_nonneg_left he se.pos.le,
    mul_le_mul_of_nonneg_right hη (sq_nonneg (b+1))]

def Suite (S : Finset (Msg L)) :=
  (∀ v ∈ S, U.Contains (bit M se hu v)) ∧
    (∀ u, U.cost u ≤ S.card * (2*η*(b+1)^2))

theorem suite_exists (S : Finset (Msg L)) :
    ∃ (Z : Type) (inst : Fintype Z), letI := inst; ∃ U : Side L Z, U.Suite M se hu S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,empty L,by simp,?_⟩
    intro u
    rw [cost_formula]
    simp only [ratio,empty_weight]
    simp [empty,uniform]
  | @insert v s hv ih =>
    obtain ⟨A,inst,V,hc,hb⟩ := ih
    let B := bit M se hu v
    refine ⟨A × Bool,inferInstance,V.append B,?_,?_⟩
    · intro u h
      rcases Finset.mem_insert.mp h with h|h
      · subst u
        exact contains_last V B
      · exact contains_append B V _ (hc u h)
    · intro u
      rw [append_cost,Finset.card_insert_of_notMem hv,Nat.cast_succ,add_mul,one_mul]
      apply add_le_add (hb _)
      exact (expect_mono (V.prob u) (f := fun y => B.cost (V.posterior y u))
        (g := fun _ => 2*η*(b+1)^2) (fun _ => bit_upper M se hu v _)).trans_eq
        ((V.prob u).expect_const _)

variable [DecidableEq L] {n m : ℕ} [NeZero n] [NeZero m]

theorem density_add_le {C : ℝ} (sm : Small (t/n) b) (h : ∀ u, U.cost u ≤ C)
    (hu : ∀ a i, M.kernel a i ≤ b) :
    (W.append U).density M t m n ≤ W.density M t m n + C := by
  apply sub_le_iff_le_add'.mp
  apply (W.two_costs U M m sm hu).2.trans
  exact (integral_mono (compact_int U.cost_cont) (integrable_const C) h).trans_eq (by simp)

theorem rounds_le {C : ℝ} (sm : Small (t/n) b) (h : ∀ u, U.cost u ≤ C)
    (hu : ∀ a i, M.kernel a i ≤ b) (k : ℕ) :
    (W.rounds U k).density M t m n ≤ W.density M t m n + k*C := by
  induction k with
  | zero => simp [rounds]; exact le_rfl
  | succ k ih =>
    apply ((W.rounds U k).density_add_le U M sm h hu).trans
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact add_le_add ih le_rfl

end Side
end Visibility
