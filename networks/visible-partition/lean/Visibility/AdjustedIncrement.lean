module
public import Visibility.MarkedTangent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


open MarkFlow
variable {c C : ℝ}

def adjacentCost (n : ℕ) (t b d ρ c C D : ℝ) :=
  let s := oldDensity n t
  let A := cavityCap M s b ρ n D
  let B := burdenCap s b ρ (Fintype.card L) n (diagonalCost M s b) D
  incrementCost (Fintype.card L) n s b c C A +
    s*tangentCost (Fintype.card L) n d b t B

omit [NeZero n] [DecidableEq L] in
theorem full_sub (t : ℝ) (F G : Eval (Labels n L)) :
    W.fullEval M t (fun Q => F Q-G Q) = W.fullEval M t F-W.fullEval M t G := by
  simp only [fullEval,condition,expect_sub]

theorem adjusted_increment (ht : 0 < t) (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hp : 0 < ρ)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (hc : b ≤ c) (hi : d⁻¹ ≤ c) (h₂ : 2 ≤ c)
    (hC : 0 ≤ C) (hW : MomentBound W C) :
    let s := oldDensity n t
    W.graphPrice M t (M.iid (n+1))-W.graphPrice M t (M.iid n) ≤
      W.fullEval M (n := n) s (fun Q => W.adjustedPotential M s (emp Q)) +
        adjacentCost M n t b d ρ c C (W.meanDependence M t (n+1)) := by
  intro s
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs := old_pos ht hn
  have hl := old_lt ht n
  have hs' := sm.reduce (div_pos hs hn) (div_le_div_of_nonneg_right hl.le hn.le)
  have ht' : Small (t/((n+1:ℕ):ℝ)) b := by rw [← old_rate hn];exact hs'
  have he := W.marked_increment M ht' (fun a i => (hw a i).2)
  have ha := W.mean_star M hs hd hs' hw hc hi h₂ hC hW
    (W.full_post_budget M ht hs' hd hp hw hρ)
  have hh := W.marked_tangent M hd sm hw hs hl
  rw [old_gap] at hh
  have hb := W.full_burden M ht hs' hd hp hw hρ
  have hu := GraphKL.width_pos hd sm.hpos
  have hk := sm.hpos
  have hv := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb)
    (show 0 ≤ s*(GraphKL.width d b*b/2*Fintype.card L) by unfold s; positivity)
  simp only [adjustedPotential,full_sub,full_mul,adjacentCost]
  unfold tangentCost at *
  change s * _ ≤ _ at hh
  unfold s at *
  linarith only [he,(abs_le.mp ha).2,hh,hv]

end Side
end Visibility
