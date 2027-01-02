module
public import Visibility.TransferSite

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


open MarkFlow
variable {c C R ε r : ℝ}
universe v

def vertexError (n : ℕ) (t b d ρ c C A B D E : ℝ) :=
  let s := oldDensity n t
  B*(|s-t|+E) + A*motionCost M s b d ρ n D + adjacentCost M n t b d ρ c C D

theorem vertex_upper (R C : ℝ) (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hε : 0 < ε)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hp : 0 < ρ)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (hc : b ≤ c) (hi : d⁻¹ ≤ c) (h₂ : 2 ≤ c)
    (hC : 0 ≤ C) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
    ∀ (n : ℕ) [NeZero n] (t : ℝ), 0 < t → t ≤ R → Small (t/n) b →
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
      W.graphPrice M t (M.iid (n+1))-W.graphPrice M t (M.iid n) ≤
      W.potential M t (averageLaw M W t (n+1)) + ε +
        vertexError M n t b d ρ c C A B (W.meanDependence M t (n+1))
          (graphDispersion M W t (n+1) hd b r) := by
  obtain ⟨A,B,ha,hB,h⟩ := site_comparison.{v} M R C hd hb hr hε
  refine ⟨A,B,ha,hB,?_⟩
  intro n _ t ht ht' sm Y _ W hW
  let s := oldDensity n t
  let μ := averageLaw M W t (n+1)
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs := old_pos ht hn
  have hl := old_lt ht n
  have hs' := sm.reduce (div_pos hs hn) (div_le_div_of_nonneg_right hl.le hn.le)
  have h₁ := W.adjusted_increment M ht hd sm hw hp hρ hc hi h₂ hC hW
  have h₂ := W.transfer_site M ht hd hs' hw hp hρ ha
    (a := W.potential M t μ + ε+B*|s-t|) (B := B)
    (fun Q => W.adjustedPotential M s (emp Q))
    (fun P => radius (gap (emp P) μ) hd b r ^ 2)
    (fun Q P => by
      have hh := h W hW s t ⟨hs.le,hl.le.trans ht'⟩ ⟨ht.le,ht'⟩ n Q P μ
        (average_prior M W _ _)
      rw [mul_add,← add_assoc] at hh
      exact hh)
  apply h₁.trans
  apply (add_le_add h₂ le_rfl).trans_eq
  rw [vertexError,graphDispersion]
  dsimp only [s,μ]
  ring

end Side
end Visibility
