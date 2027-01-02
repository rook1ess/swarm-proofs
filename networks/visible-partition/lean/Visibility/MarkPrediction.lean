module
public import Visibility.MarkLoss
public import Visibility.PinList
public import Visibility.CavityStep

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin
variable {L C : Type*} [Fintype L] [DecidableEq L] {M : SBM L} {π : Grouping L C}
    {n : ℕ} [NeZero n] {t b : ℝ}

def intensity (M : SBM L) (h : Mark (Fin n)) (x : Labels n L) (a : L) :=
  (uniform (Fin n)).expect fun i => M.kernel a (x i) * h.val i

def Separated (M : SBM L) (π : Grouping L C) (δ : ℝ) (h : Mark (Fin n)) (x : Labels n L) :=
  ∀ p, cross π p → δ ≤ |M.intensity h x p.1 - M.intensity h x p.2|

omit [DecidableEq L] in
theorem mark_interval (c : Mark L) (u : Msg L) :
    linearTest c.val u ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (c.property i).1 (u.property.1 i)
  · apply le_trans _ u.property.2.le
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (u.property.1 i) (c.property i).2

def toMark (c : Mark L) (Q : FiniteLaw (Labels n L)) : Mark (Fin n) :=
  ⟨fun i => linearTest c.val (message Q (labelsAt n i)),fun _ => mark_interval c _⟩

theorem intensity_mean (c : Mark L) (Q : FiniteLaw (Labels n L)) (a : L) :
    Q.expect (fun x => M.intensity (toMark c Q) x a) = M.response c.val (emp Q) a := by
  rw [response,emp,empirical_eval _ _ _ (g := fun u => M.field a u * linearTest c.val u)
    ((M.field_cont a).mul (linear_cont c.val))]
  unfold intensity
  rw [swap_expect]
  apply expect_congr
  intro i
  rw [expect_mul_right,field,msg_sum]
  rfl

theorem intensity_deviation (hb : 0 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (c : Mark L) (Q : FiniteLaw (Labels n L)) (a : L) :
    Q.expect (fun x => |M.intensity (toMark c Q) x a - M.response c.val (emp Q) a|) ≤
      b * Real.sqrt (defect (uniform (Fin n)) (labelsAt n) Q) := by
  let h := toMark c Q
  let g := fun (i : Fin n) (j : L) => M.kernel a j * h.val i
  have hg (i j) : |g i j| ≤ b := by
    unfold g
    rw [abs_of_nonneg (mul_nonneg (M.positive _ _).le (h.property i).1)]
    exact (mul_le_of_le_one_right (M.positive _ _).le (h.property i).2).trans (hu a j)
  let S := fun x => M.intensity h x a
  have hv : Q.covariance S S ≤ b^2 * defect (uniform (Fin n)) (labelsAt n) Q :=
    variance_table _ _ Q g hg
  rw [covariance_centered] at hv
  rw [← intensity_mean]
  apply (le_abs_self _).trans
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,
    Real.sq_sqrt (defect_pos _ _ _)]
  apply (sq_expect_le_expect_sq _ _).trans
  simp only [sq_abs]
  simp only [sq] at hv ⊢
  exact hv

end SBM
end Visibility
