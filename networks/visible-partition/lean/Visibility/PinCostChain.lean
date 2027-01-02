module
public import Visibility.PinVertex

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {I X Y A : Type*} [Fintype I] [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A]
    (K : X → FiniteLaw Y) (r : FiniteLaw Y) (p : FiniteLaw I) (V : I → X → A)

theorem price_change (hk : ∀ x y, 0 < (K x).weight y) (hr : ∀ y, 0 < r.weight y)
    (v : X → A) (Q : FiniteLaw X) :
    |condition (Pin.reveal v) (price K r) Q - Pin.next p V (price K r) Q| ≤ Fintype.card A := by
  have h := price_step K r Q (Pin.reveal v) hk hr
  have h₁ := p.expect_mono fun i => (price_step K r Q (Pin.reveal (V i)) hk hr).1
  have h₂ := p.expect_mono fun i => (price_step K r Q (Pin.reveal (V i)) hk hr).2
  simp only [expect_sub,expect_const] at h₁ h₂
  change |condition _ _ _ - p.expect (fun i => condition (Pin.reveal (V i)) (price K r) Q)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith [h.1,h.2]

end Pin

namespace SBM
open Pin Grow GraphKL Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] {n m : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

omit [DecidableEq L] [NeZero n] in
theorem graph_positive (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (x : Labels n L) (g : Graph n) : 0 < (M.channel t x).weight g := by
  rw [Model.channel_eq]
  apply trial_pos
  intro i
  exact ⟨mul_pos sm.pos (M.positive _ _), (sm.bound (hu _ _)).trans_lt (by norm_num)⟩

theorem pinCost_chain (sm : Small (t/((n+1:ℕ):ℝ)) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (hm : 0 < m) :
    let s := oldDensity n t
    |M.pinCost t m (n+1) - (M.pinCost s m n +
      sample (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel s) m (M.birthKL s))| ≤
      m*(Fintype.card L:ℝ)/(n+1) := by
  intro s
  rw [← M.skip_chain (n := n) sm hu m]
  exact avoid_pins (labelsAt (n+1)) (F := M.graphCost t)
    (price_change (M.channel t) (reference _ _) _ _ (M.graph_positive sm hu)
      (null_pos sm.domain) (labelsAt (n+1) 0)) (by positivity) hm _

theorem pinCost_divergence (sm : Small (t/n) b) (m : ℕ) :
    M.pinCost t m n = randomPins (uniform (Fin n)) (labelsAt n) m
      (fun Q => divergence Q (M.weights n) (t/n)) (M.iid n) := by
  unfold pinCost graphCost
  simp only [GraphKL.price_eq _ sm.domain,Model.channel_eq]
  rfl

theorem pinCost_bound {d : ℝ} (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hm : 0 < m) :
    M.pinCost t m n - (n:ℝ) * M.entropy n t ∈ Set.Icc (0:ℝ) (m*Fintype.card L) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [M.pinCost_divergence sm,Model.entropy,mul_div_cancel₀ _ hn.ne']
  exact pins_divergence _ _ _ hd sm (M.edge_box hw) hm

end SBM
end Visibility
