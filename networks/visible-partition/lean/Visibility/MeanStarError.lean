module
public import Visibility.AdjustedSite

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


open MarkFlow Visibility.Star
variable {C c D : ℝ}

def logCap (q n : ℕ) (t b c D : ℝ) :=
  exp (-t)*exp (t*(4*(b*c)^2)) * logRisk q n t b D

def infoCap (q : ℕ) (t b C : ℝ) :=
  exp (-t)*exp (t*(4*b^2))*(((q:ℝ)+2*((q:ℝ)*C))^2*(4*q))

def incrementCost (q n : ℕ) (t b c C D : ℝ) :=
  √(logCap q n t b c D) + √(infoCap q t b C*D)

theorem mean_entropy (ht : 0 < t) (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hc : b ≤ c) (hi : d⁻¹ ≤ c)
    (h₂ : 2 ≤ c) (he : W.fullEval M (n := n) t (postBudget M t b) ≤ D) :
    W.fullEval M (n := n) t (fun Q => |M.birthKL t Q-M.psi t (emp Q)|) ≤
      √(logCap (Fintype.card L) n t b c D) := by
  apply W.full_sqrt M t
  apply (W.full_mono M t (point_entropy M ht hd sm hw hc hi h₂)).trans
  rw [full_mul,logCap]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold logRisk
  rw [full_add,full_const,full_mul,full_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity)) (by positivity)) le_rfl

theorem mean_signal (ht : 0 < t) (sm : Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (hC : 0 ≤ C) (hw : MomentBound W C)
    (he : W.fullEval M (n := n) t (postBudget M t b) ≤ D) :
    W.fullEval M (n := n) t
      (fun Q => |M.rootTest t W.signal Q-M.bpValue t (emp Q) W.signal|) ≤
        √(infoCap (Fintype.card L) t b C*D) := by
  have hl := W.signal_lip hw
  have hh := W.full_mono M t (n := n) (point_birth M sm ht.le hu W.signal
    (mul_nonneg (Nat.cast_nonneg _) hC) hl)
  rw [full_mul] at hh
  apply W.full_sqrt M t
  have hb := sm.hpos
  have hn : 0 ≤ W.fullEval M (n := n) t (postBudget M t b) := by
    apply expect_nonneg
    intro y
    apply expect_nonneg
    intro g
    apply Finset.sum_nonneg
    intro a _
    have hp (P : FiniteLaw (Labels n L)) : 0 ≤ pointBudget M t b a P := by
      have := dependence_nonneg (uniform (Fin n)) (labelsAt (L := L) n) P
      have := P.expect_nonneg (fun x => sq_nonneg (M.labelErr a x))
      unfold pointBudget SBM.listScale SBM.quadraticCost
      positivity
    exact hp _
  have hh' : testCharge t b (Fintype.card L*C) W.signal ≤
      infoCap (Fintype.card L) t b C := by
    unfold testCharge infoCap
    gcongr
    exact W.signal_cap
  exact hh.trans (mul_le_mul hh' he hn (by unfold infoCap;positivity))

theorem mean_star (ht : 0 < t) (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hc : b ≤ c) (hi : d⁻¹ ≤ c) (h₂ : 2 ≤ c)
    (hC : 0 ≤ C) (hW : MomentBound W C)
    (he : W.fullEval M (n := n) t (postBudget M t b) ≤ D) :
    |W.fullEval M (n := n) t (W.chargeStar M t) -
      W.fullEval M (n := n) t (fun Q => W.adjustedSite M t (emp Q))| ≤
        incrementCost (Fintype.card L) n t b c C D := by
  apply (graph_abs M W t _ _).trans
  rw [incrementCost]
  apply le_trans _ (add_le_add (W.mean_entropy M ht hd sm hw hc hi h₂ he)
    (W.mean_signal M ht sm (fun a i => (hw a i).2) hC hW he))
  rw [← W.full_add]
  apply W.full_mono
  intro Q
  dsimp only
  rw [W.star_difference]
  exact abs_sub _ _

end Side
end Visibility
