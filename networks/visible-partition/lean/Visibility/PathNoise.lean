module
public import Visibility.PathQuadratic

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}

open Ordered MarkFlow
variable {p : Children L k} {r : Msg L} {i a : L × L}

variable [Nonempty L] [DecidableEq L] {ρ : ℝ}


def deviationAt (p : Children L k) (i : L × L) (r v : Msg L) :=
  column M p i.1 v - column M p i.1 r / column M p i.2 r * column M p i.2 v

theorem observe_column (p : Children L k) (i a : L) (r : Msg L) :
    noisy.weight a r * column M p i (noisy.posterior a r) =
      MarkFlow.scale L * (column M p i r + entry M p a i * r.val a) := by
  have he (v : Msg L) : column M p i v = linearTest (row M p (vertex i)) v :=
    (mix_row M p _ v).symm.trans (mix_eq _ _)
  rw [he,he,noise_read]
  rfl

theorem observe_deviation (p : Children L k) (i : L × L) (a : L) (r : Msg L) :
    noisy.weight a r * deviationAt M p i r (noisy.posterior a r) =
      MarkFlow.scale L * r.val a * deviationAt M p i r (vertex a) := by
  have h₀ := column_positive M p i.2 r
  rw [deviationAt,mul_sub,mul_left_comm (noisy.weight _ _),observe_column,observe_column]
  change _ = MarkFlow.scale L * r.val a *
    (entry M p a i.1 - column M p i.1 r / column M p i.2 r * entry M p a i.2)
  field_simp
  ring

omit [Nonempty L] [DecidableEq L] in
theorem item_lower {Y : Type*} [Fintype Y] (H : Side L Y) (p : Children L k)
    (i : L × L) (r : Msg L) (a : Y) :
    (H.weight a r * deviationAt M p i r (H.posterior a r))^2 ≤
      total M p * gain H r (test M p i) := by
  let f := column M p i.1
  let g := column M p i.2
  have hp := H.weight_pos a r
  have hq := column_positive M p i.2 (H.posterior a r)
  have hn : H.weight a r ≤ 1 := (Finset.single_le_sum (f := fun y => H.weight y r)
    (fun y _ => (H.weight_pos y r).le) (Finset.mem_univ a)).trans_eq (H.total r)
  have hb : H.weight a r * g (H.posterior a r) ≤ total M p :=
    (mul_le_of_le_one_left hq.le hn).trans (column_le M p i.2 _)
  have hr := square_expansion (column_form M p i.1) (column_form M p i.2)
    (column_positive M p i.2)
  have hs (y : Y) := mul_nonneg (H.weight_pos y r).le
    (square_rem_pos f (column_positive M p i.2) r (H.posterior y r))
  rw [test,gain_expansion H r hr]
  apply le_trans _ (mul_le_mul hb (Finset.single_le_sum (fun y _ => hs y) (Finset.mem_univ a))
    (hs a) (total_pos M _).le)
  change _ ≤ _ * column M p i.2 (H.posterior a r) *
    (_ * ((deviationAt M p i r (H.posterior a r))^2/column M p i.2 (H.posterior a r)))
  apply le_of_eq
  field_simp

end Walk
end Visibility
