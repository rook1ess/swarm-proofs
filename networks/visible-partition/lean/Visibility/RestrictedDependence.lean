module
public import Visibility.IsolatedCovariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

theorem omit_one {f : Fin (n+1) → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (uniform (Fin n)).expect (fun i => f i.succ) ≤ 2*(uniform (Fin (n+1))).expect f := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [expect_uniform,expect_uniform,Fintype.card_fin,Fintype.card_fin,Nat.cast_succ,
    Fin.sum_univ_succ,← mul_div_assoc,div_le_div_iff₀ hn (by positivity)]
  have hs : 0 ≤ ∑ i : Fin n, f i.succ := Finset.sum_nonneg fun _ _ => hf _
  nlinarith only [mul_nonneg hn.le (hf 0),mul_le_mul_of_nonneg_right h hs]

def burden (P : FiniteLaw (Labels n L)) :=
  dependence (uniform (Fin n)) (labelsAt n) P

def reduced (P : FiniteLaw (Labels (n+1) L)) :=
  dependence (uniform (Fin n)) (SBM.oldLabels n) P

theorem reduced_bound (P : FiniteLaw (Labels (n+1) L)) :
    reduced P ≤ 4*burden P := by
  let f := fun (i j : Fin (n+1)) =>
    ∑ b, ∑ a, P.covariance (indic (labelsAt _ i) a) (indic (labelsAt _ j) b) ^ 2
  have hf (i j) : 0 ≤ f i j := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha := expect_mono (uniform (Fin n)) fun i => omit_one (hf i.succ)
  rw [expect_mul_left] at ha
  have hb := omit_one (f := fun i => (uniform (Fin (n+1))).expect (f i))
    (fun i => expect_nonneg _ (hf i))
  apply ha.trans
  apply (mul_le_mul_of_nonneg_left hb two_pos.le).trans_eq
  rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
  rfl

omit [DecidableEq L] [NeZero n] in
theorem isolate_bound (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) {F : Eval (Labels (n+1) L)} (hF : ∀ P, 0 ≤ F P) :
    M.listMass t Q (nilList n) * F (M.after t Q (neighbors (nilList n))) ≤
      exp t * M.inspectTest t F Q := by
  have he : Visibility.Star.factor t (nilList n) = exp t := by
    have hi : Function.Injective (nilList n) := fun i => Fin.elim0 i
    simp [Visibility.Star.factor,hi]
  rw [M.mass_factor sm hu,he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact Finset.single_le_sum (f := fun y => (M.birth t Q).weight y*F (M.after t Q y))
    (fun y _ => mul_nonneg ((M.birth t Q).nonneg _) (hF _)) (Finset.mem_univ _)

theorem isolated_dep (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) :
    M.listMass t Q (nilList n) *
      condition (W.atLabel 0).kernel reduced (M.after t Q (neighbors (nilList n))) ≤
      exp t * (4*W.receive M t burden Q) := by
  apply (isolate_bound M sm hu Q (F := condition (W.atLabel 0).kernel reduced)
    (fun _ => expect_nonneg _ fun _ => dependence_nonneg _ _ _)).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold receive inspectTest
  rw [← expect_mul_left]
  apply expect_mono
  intro y
  rw [condition,condition,← expect_mul_left]
  exact expect_mono _ fun _ => reduced_bound _

end Side
end Visibility
