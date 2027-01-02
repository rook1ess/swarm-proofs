module
public import Visibility.WitnessMove

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

theorem graph_sqrt (t : ℝ) (m : ℕ) {F : Eval (Labels n L)} {B : ℝ}
    (h : M.graphEval t m (fun Q => F Q ^ 2) ≤ B) :
    M.graphEval t m (fun Q => |F Q|) ≤ √B := by
  let U := M.graphEval t m (fun Q => |F Q|)
  have he : U^2 ≤ B := by
    apply le_trans _ h
    apply (sq_expect_le_expect_sq _ _).trans
    apply expect_mono
    intro y
    simpa only [sq_abs] using pins_jensen (uniform (Fin n)) (labelsAt n)
      ((M.iid n).posterior (M.channel t) y) m (fun Q => |F Q|)
  exact (le_abs_self U).trans ((Real.sqrt_sq_eq_abs U).symm.le.trans (Real.sqrt_le_sqrt he))

def moveScale (t b d : ℝ) (n m : ℕ) :=
  (Fintype.card L:ℝ)^2 * (exp (-t)*exp (t*d⁻¹*(4*b^2)) * (exp (t*b)*M.oldScale t b n m))

theorem mean_shift_sharp (sm : Small (t/n) b) (hb : 1 ≤ b) {d : ℝ} (hd : 0 < d)
    (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) (hm : 0 < m) :
    M.graphEval (n := n) t m (M.shift t) ≤ √(M.moveScale t b d n m) := by
  apply le_trans _ (M.graph_sqrt (n := n) t m (F := M.shift t) ?_)
  · exact sample_mono _ _ _ _ _ fun _ => le_abs_self _
  apply le_trans _ (M.sample_move_risk sm hb hd hw hm (M.channel t))
  exact sample_mono _ _ _ _ _ fun Q => sq_expect_le_expect_sq (M.birth t Q) _

theorem witness_inspect (sm : Small (t/n) b) (ht : 0 ≤ t) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v)
    (Q : FiniteLaw (Labels n L)) :
    M.inspectTest t (localTest (M.witnessTest ht f) 0) Q ≤
      costMove t b ‖f‖ C * (2/((n:ℝ)+1)+M.shift t Q) +
      resSize t b ‖f‖ * |M.rootTest t f Q - M.bpValue t (emp Q) f| := by
  let F := M.witnessTest ht f
  have h (y) :
      localTest F 0 (M.after t Q y)-F (M.newRoot t Q y,emp Q) ≤
        costMove t b ‖f‖ C * (2/((n:ℝ)+1)+
          moveCost (uniform (Fin n)) (labelsAt n) Q (Q.posterior (M.updateOld t) y)) := by
    rw [localTest,vertex,M.after_root sm hu]
    apply (le_abs_self _).trans
    have hv := M.witness_move ht sm.hpos hu f hc hl (M.newRoot t Q y) (M.after t Q y) Q
    simp only [siteDist,moveDist,vertex,M.after_old sm hu] at hv
    exact hv
  have he := expect_mono (M.birth t Q) h
  rw [expect_sub,expect_mul_left,expect_add,expect_const] at he
  apply (sub_le_iff_le_add.mp he).trans
  apply add_le_add le_rfl
  change M.singleTest t (M.witnessTest ht f) Q ≤ _
  rw [M.witness_single]
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (M.res_size ht hu f Q) (abs_nonneg _)

end SBM
end Visibility
