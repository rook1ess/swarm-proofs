module
public import Visibility.EmpiricalStability

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Grow Visibility.Star Real Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] {n m : ℕ} [NeZero n]
  (M : SBM L) {t b C ε : ℝ}

def vertex (i : Fin n) (Q : FiniteLaw (Labels n L)) := message Q (labelsAt n i)

def localTest (F : C(Msg L × Law L,ℝ)) (i : Fin n) (Q : FiniteLaw (Labels n L)) :=
  F (vertex i Q,emp Q)

def singleTest (t : ℝ) (F : C(Msg L × Law L,ℝ)) (Q : FiniteLaw (Labels n L)) :=
  (M.birth t Q).expect fun y => F (M.newRoot t Q y,emp Q)

theorem local_shift (F : C(Msg L × Law L,ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] {t b : ℝ} (_ : Small (t/n) b)
      (_ : ∀ a i, M.kernel a i ≤ b) (Q : FiniteLaw (Labels n L)),
      |M.inspectTest t (localTest F 0) Q - M.singleTest t F Q| ≤
        ε + C*(1/((n:ℝ)+1) + M.shift t Q) := by
  obtain ⟨c,hc,h⟩ := shift_stable F.continuous hε
  refine ⟨c,hc,?_⟩
  intro n inst t b sm hu Q
  rw [inspectTest,singleTest,← expect_sub]
  apply (abs_expect_sum _ _).trans
  let G := fun y => moveCost (uniform (Fin n)) (labelsAt n) Q (Q.posterior (M.updateOld t) y)
  have he (y) :
      |localTest F 0 (M.after t Q y) - F (M.newRoot t Q y,emp Q)| ≤
        ε + c*(1/((n:ℝ)+1)+G y) := by
    rw [localTest,vertex,M.after_root sm hu]
    have hh := h n (M.newRoot t Q y) (fun i => vertex i (M.after t Q y)) (fun i => vertex i Q)
    simp only [shiftDist,vertex,M.after_old sm hu] at hh
    exact hh
  apply (expect_mono _ he).trans_eq
  rw [expect_add,expect_const,expect_mul_left,expect_add,expect_const]
  rfl

theorem remove_root (F : C(Msg L × Law L,ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] {t b : ℝ} (_ : Small (oldDensity n t/n) b)
      (_ : ∀ a i, M.kernel a i ≤ b) (m : ℕ) (_ : 0 < m),
      let s := oldDensity n t
      |M.graphEval t m (localTest F (0 : Fin (n+1))) - M.graphEval (n := n) s m (M.singleTest s F)| ≤
        m*(2*‖F‖)/(n+1) + (ε + C*(1/((n:ℝ)+1) + exp (s*b)*Fintype.card L *
          √((Fintype.card L:ℝ)/√m))) := by
  obtain ⟨C,hC,h⟩ := M.local_shift F hε
  refine ⟨C,hC,?_⟩
  intro n inst t b sm hu m hm s
  apply (abs_sub_le _ (M.graphEval (n := n) s m (M.inspectTest s (localTest F 0))) _).trans
  apply add_le_add (M.graph_split sm hu hm (norm_nonneg F) (fun _ => F.norm_coe_le_norm _))
  rw [graphEval,graphEval,← Pin.sample_sub]
  apply (sample_abs _ _ _ _ _).trans
  apply (sample_mono (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel s) m
    (G := fun Q => ε+C*(1/((n:ℝ)+1)+M.shift s Q)) (h n sm hu)).trans
  rw [Pin.sample_add,Pin.sample_const _ _ _ _ hm,Pin.sample_mul,Pin.sample_add,
    Pin.sample_const _ _ _ _ hm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (M.mean_old_shift sm hu m)) hC)

end SBM
end Visibility
