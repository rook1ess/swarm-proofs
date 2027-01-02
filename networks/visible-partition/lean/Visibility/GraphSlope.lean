module
public import Visibility.PinnedEnergy

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin GraphKL Astra.Binary

namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L)
  {n m : ℕ} [NeZero n] {b d s t : ℝ}

theorem empirical_prediction (hd : 0 < d) (hb : 1 ≤ b)
    (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) (hm : 0 < m) (t : ℝ) :
    |pinnedInfo (M.iid n) (uniform (Fin n)) (labelsAt n) m (M.weights n) (t/n) / (n:ℝ)^2 -
      M.pinnedH t m n| ≤ samplingCost (L := L) b d m n := by
  let F := randomPins (uniform (Fin n)) (labelsAt n) m (edgeInfo (M.weights n))
  have he : pinnedInfo (M.iid n) (uniform (Fin n)) (labelsAt n) m (M.weights n) (t/n) =
      (M.law n t).expect fun g => F (M.post t g) := by
    unfold Model.law Model.post
    rw [Model.channel_eq]
    rfl
  rw [he,pinnedH,← expect_div,← expect_sub]
  exact abs_expect_le _ fun g => M.sampled_error (M.post t g) hd hb hw hm

def slopeCost (d b t : ℝ) (m n : ℕ) :=
  samplingCost (L := L) b d m n + t/n * edgeCost d b

/-- Bounds on the actual simple-graph per-vertex KL, without an assumption
on its limit. The two endpoints only need the same fixed number of pins. -/
theorem graph_slope (hd : 0 < d) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)
    (hm : 0 < m) (hs : 0 < s) (hst : s < t) (ht : Small (t/n) b) :
    (t-s) * (M.pinnedH s m n - slopeCost (L := L) d b t m n) -
      m*(Fintype.card L:ℝ)/n ≤ M.entropy n t - M.entropy n s ∧
    M.entropy n t - M.entropy n s ≤
      (t-s) * (M.pinnedH t m n + slopeCost (L := L) d b t m n) +
        m*(Fintype.card L:ℝ)/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let P := fun u => pinnedInfo (M.iid n) (uniform (Fin n)) (labelsAt n) m (M.weights n) (u/n)
  let A := fun u => divergence (M.iid n) (M.weights n) (u/n)
  let e := (t/(n:ℝ))*edgeCost d b
  let N := (Fintype.card (Edge n):ℝ)
  let K := (m:ℝ)*Fintype.card L
  have hu := pin_secant (M.iid n) (uniform (Fin n)) (labelsAt n) hd ht (M.edge_box hw) hm
    (div_pos hs hn) (div_lt_div_of_pos_right hst hn)
  rw [← sub_div] at hu
  change (t-s)/(n:ℝ) * (P s - N*e) - K ≤ A t - A s ∧
    A t - A s ≤ (t-s)/(n:ℝ) * (P t + N*e) + K at hu
  have h₁ : (t-s)*(P s/(n:ℝ)^2-N*e/(n:ℝ)^2) - K/n ≤ M.entropy n t - M.entropy n s := by
    change _ ≤ A t/n - A s/n
    rw [← sub_div (A t) (A s)]
    apply le_trans _ (div_le_div_of_nonneg_right hu.1 hn.le)
    field_simp
    exact le_rfl
  have h₂ : M.entropy n t - M.entropy n s ≤ (t-s)*(P t/(n:ℝ)^2 + N*e/(n:ℝ)^2) + K/n := by
    change A t/n - A s/n ≤ _
    rw [← sub_div]
    apply (div_le_div_of_nonneg_right hu.2 hn.le).trans_eq
    field_simp
  have he : N*e/(n:ℝ)^2 ≤ e := by
    rw [div_le_iff₀ (by positivity),mul_comm e]
    exact mul_le_mul_of_nonneg_right (edge_count n) (mul_pos ht.pos (cost_pos hd ht.hpos)).le
  have H (u) := abs_le.mp (M.empirical_prediction (n := n) hd ht.top hw hm u)
  have Ha := (H s).1
  have Hb := (H t).2
  unfold slopeCost
  constructor
  · apply le_trans _ h₁
    apply sub_le_sub _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr hst).le
    unfold P e at *
    linarith
  · apply h₂.trans
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr hst).le
    unfold P e at *
    linarith

end SBM
end Visibility
