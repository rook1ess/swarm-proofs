module
public import Visibility.EditProjection

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open NoiseFloor
variable {A : Side (Labels n L) Y} (M : SBM L)

omit [Fintype L] in
theorem GramBound.jumps (h : GramBound A C) (hc : 0 ≤ C)
    (F : Y → ℝ) (x : Labels n L) (a : L) :
    ∑ i, plus (fun u => (A.kernel u).expect F) i x a ≤ C*var (A.kernel x) F := by
  apply le_trans _ (h.project hc x a F)
  apply Finset.sum_le_sum
  intro i _
  rw [plus,jump]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem GramBound.hidden (h : GramBound A C) (hc : 0 ≤ C) (F : Y → ℝ) :
    var (M.iid n) (fun x => (A.kernel x).expect F) ≤
      2*C*inputVariance (M.iid n) A F := by
  have : Nonempty L := M.inhabited
  let G := fun x => (A.kernel x).expect F
  let p := fun _ : Fin n => M.prior
  apply (variance_aux p G Finset.univ
    (fun _ _ e => congrArg G (funext fun i => e i (Finset.mem_univ _)))).trans
  have he (x) : M.prior.expect (fun a => ∑ i, plus G i x a) ≤ C*var (A.kernel x) F :=
    (expect_mono M.prior (h.jumps hc F x)).trans_eq (expect_const _ _)
  have hh := expect_mono (pi p) he
  simp only [expect_mul_left,expect_fintype_sum] at hh
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh zero_le_two

theorem GramBound.output (h : GramBound A C) (hc : 0 ≤ C) :
    VarianceBound (M.iid n) A (1+2*C) := by
  intro F
  rw [total_variance,add_mul,one_mul]
  exact add_le_add le_rfl (h.hidden M hc F)

end MarkFlow
end Visibility
