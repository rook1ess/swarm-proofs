module
public import Visibility.ObservationBudget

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

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable [Nonempty L] [DecidableEq L] [NeZero n] (H : Side L Y)

include hd in
omit [Nonempty L] in
theorem graph_budget {a T : ℝ}
    (hT : t ≤ T) (ha : 0 < a) (hB : 2*b ≤ B) (h : Band H a B)
    (hr : ∀ Q : FiniteLaw (Labels n L), Side.burden Q ≤ D * gapInfo (site H n) Q) :
    Budget (M.network sm (fun s j => (hw s j).2)) (site H n)
      (networkCost T d b a B (Fintype.card L) * D * n) := by
  refine ⟨edgeBudget M t d b n,fun k => graph_controls M _ hd sm hw,fun P => ?_⟩
  have hb := sm.hpos
  have ht : 0 < t := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos
  have hC : networkCost t d b a B (Fintype.card L) ≤ networkCost T d b a B (Fintype.card L) := by
    unfold networkCost pairConstant
    gcongr
  have hp : 0 ≤ networkCost T d b a B (Fintype.card L) := by
    have := ht.trans_le hT
    unfold networkCost pairConstant; positivity
  apply (edge_drift M P hd sm hw H ha hB h).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n))
    (hr P) (dependence_nonneg _ _ _) (mul_nonneg hp (Nat.cast_nonneg _))).trans_eq
  ring

include hd sm hw in
theorem boost_budget {a T : ℝ} (hT : t ≤ T) (ha : 0 < a) (hB : 2*b ≤ B) (h : Band (boost H) a B) :
    Budget (M.network sm (fun s j => (hw s j).2)) (site (boost H) n)
      (networkCost T d b a B (Fintype.card L) * rankCost L * n) :=
  graph_budget M hd sm hw (boost H) hT ha hB h (fun Q => boost_rank Q H)

theorem boost_self (n : ℕ) [NeZero n] {a : ℝ} (ha : 0 < a) (h : Band (boost H) a B) :
    Budget (site (boost H) n) (site (boost H) n) (4*(1+B/a)/(1/2)) :=
  own_budget _ ha (band_site h _) (by norm_num) (boost_retains H _)

end MarkFlow
end Visibility
