module
public import Visibility.SplitSide

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

def meanDependence (t : ℝ) (n : ℕ) [NeZero n] := W.fullEval M (n := n) t burden

theorem full_burden (ht : 0 < t) (sm : Small (oldDensity n t/n) b)
    (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a) :
    let s := oldDensity n t
    W.meanDependence M s n ≤
      burdenCap s b ρ (Fintype.card L) n (diagonalCost M s b) (W.meanDependence M t (n+1)) := by
  intro s
  have hs := old_pos ht (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hu (a i) := (hw a i).2
  rw [meanDependence,meanDependence,W.full_split M sm hu,
    W.full_append M sm hu,W.full_append M sm hu]
  exact W.mean_burden M sm hs.le hd hp hw hρ _

theorem full_post_budget (ht : 0 < t) (sm : Small (oldDensity n t/n) b)
    (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a) :
    let s := oldDensity n t
    W.fullEval M (n := n) s (postBudget M s b) ≤
      cavityCap M s b ρ n (W.meanDependence M t (n+1)) := by
  intro s
  have hs := old_pos ht (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hu (a i) := (hw a i).2
  rw [meanDependence,W.full_split M sm hu,W.full_append M sm hu,W.full_append M sm hu]
  exact W.mean_post_budget M sm hs.le hd hp hw hρ _

theorem full_coordinate (ht : 0 < t) (sm : Small (oldDensity n t/n) b) (hb : 1 ≤ b)
    (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a) (l : L) :
    let s := oldDensity n t
    W.fullEval M (n := n) s (fun Q => W.receive M s (shiftCoord l Q) Q) ≤
      coordScale s b d ρ * cavityCap M s b ρ n (W.meanDependence M t (n+1)) := by
  intro s
  have hs := old_pos ht (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have he := W.full_post_budget M ht sm hd hp hw hρ
  dsimp only at he
  rw [W.full_append M sm (fun a i => (hw a i).2)] at he ⊢
  have h := W.coord_bound M sm hs.le hb hd hp hw hρ
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by unfold coordScale; positivity :
    0 ≤ coordScale s b d ρ))
  unfold condition
  rw [← expect_mul_left]
  exact expect_mono _ fun _ => h _ l

end Side
end Visibility
