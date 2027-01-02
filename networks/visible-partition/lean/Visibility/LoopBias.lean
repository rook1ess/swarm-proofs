module
public import Visibility.TraceModel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open DegreeTest Cycles
variable {n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    {M : SBM L} {w : ℕ → ℝ} {b : ℝ}

theorem ideal_bound (h : Window M b n) (hw : UnitWeight w) (k : ℕ) :
    |idealCount M w k| ≤ b^(k+3) := by
  rw [← trace_mean]
  apply abs_expect_le
  intro z
  rw [productPath,Finset.abs_prod]
  apply (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
    (fun i _ => show |rowMean M w (z i)*M.kernel (z i) (z (i+1))| ≤ b by
      rw [abs_mul,abs_of_nonneg (row_unit hw _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (row_unit hw _ _).2).trans
        (h.bounded _ _))).trans_eq
  simp [Pos]

def bias (b : ℝ) (k n : ℕ) :=
  b^(k+3)*(meanError b (k+3) n + |fraction n (k+3)-1|)

theorem bias_nonneg (hb : 0 ≤ b) (k n : ℕ) : 0 ≤ bias b k n := by
  unfold bias meanError markError
  positivity

theorem loop_bias (h : Window M b n) (hw : UnitWeight w) (k : ℕ) :
    |(M.law n 1).expect (loops w k) - idealCount M w k| ≤ bias b k n := by
  apply (abs_sub_le _ (fraction n (k+3)*idealCount M w k) _).trans
  rw [bias,mul_add]
  apply add_le_add
  · rw [← nominal_sum,show loops (n := n) w k = fun g => ∑ x : Loop k n, term w x g from rfl,
      expect_fintype_sum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have he (x : Loop k n) :
        |(M.law n 1).expect (term w x)-nominal M w (edges x) (verts x)| ≤
          cap b k n*meanError b (k+3) n := by
      simpa only [term,cap,meanError,edges_card,verts_card] using pattern_error h hw (inside x)
    apply (Finset.sum_le_sum fun x _ => he x).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    have hb := h.nonneg
    exact mul_le_mul_of_nonneg_right (cap_sum hb h.pos k)
      (by unfold meanError markError;positivity)
  rw [← sub_one_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (ideal_bound h hw k) (abs_nonneg _)

def covarianceError (b : ℝ) (k l n : ℕ) :=
  bias b k n*Cycles.diag k l + b^(k+3)*rest b k l n

theorem diag_pos (k l : ℕ) : 0 ≤ Cycles.diag k l := by
  rw [Cycles.diag]
  split <;> positivity

theorem loop_covariance (h : Window M b n) (hw : UnitWeight w) (k l : ℕ) :
    (M.law n 1).covariance (loops w k) (loops w l) ≤
      idealCount M (fun i => w i^2) k*Cycles.diag k l + covarianceError b k l n := by
  apply (loop_total h hw k l).trans
  rw [covarianceError,← add_assoc,← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (by linarith only [(abs_le.mp (loop_bias h hw.square k)).2]) (diag_pos k l)) le_rfl

end Weighted
end Visibility
