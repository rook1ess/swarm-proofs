module
public import Visibility.MixMinorant

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b δ m ρ : ℝ} {x y : L → ℝ} {r : Msg L}

variable (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
  {a z : Msg L} {l h : ℝ}


theorem prepend_drop (w : Children L (k+1)) : prepend (w 0) (drop w) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem quotient_neg (x y : L → ℝ) (v : Msg L) :
    quotient (-x) y v = -quotient x y v := by
  simp only [quotient,mix,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_div]

include hd hw

theorem ratio_upper (hy : ∀ i, 0 < y i) (hh : ∀ i, x i/y i ≤ h) (z u : Msg L) :
    quotient x y (attach M z u) ≤ h + d/b*(quotient x y z-h) := by
  have hl (i : L) : -h ≤ (-x) i / y i := by
    rw [Pi.neg_apply,neg_div]
    exact neg_le_neg (hh i)
  have he := ratio_lower M hd hw hy hl z u
  rw [quotient_neg,quotient_neg] at he
  linarith only [he]

theorem odds_range (v a : Msg L) (w : Children L k) (u : Msg L) :
    odds M w v a u ∈ Set.Icc (d/b) (b/d) := by
  induction k generalizing u with
  | zero =>
    have hl (v : Msg L) : M.link u v ∈ Set.Icc d b := by
      rw [M.link_comm,← column_link M v u]
      exact range_mean (column_box M hw v) u
    simp only [odds,value,weight,send,one_mul]
    exact ⟨(div_le_div_of_nonneg_right (hl v).1 (hd.le.trans ((hl a).1.trans (hl a).2))).trans
      (div_le_div_of_nonneg_left (M.link_pos _ _).le (M.link_pos _ _) (hl a).2),
      (div_le_div_of_nonneg_left (M.link_pos _ _).le hd (hl a).1).trans
        (div_le_div_of_nonneg_right (hl v).2 hd.le)⟩
  | succ k ih =>
    rw [← prepend_drop w,odds_step]
    exact ih _ _

theorem squeeze (w : Children L k) (v a : Msg L)
    (hh : ∀ u, odds M w v a u ∈ Set.Icc l h) (z u : Msg L) :
    odds M (prepend z w) v a u ∈ Set.Icc (l + d/b*(odds M w v a z-l))
      (h + d/b*(odds M w v a z-h)) := by
  rw [odds_step,← quotient_row,← quotient_row]
  exact ⟨ratio_lower M hd hw (row_pos M w a) (fun i => (hh (vertex i)).1) z u,
    ratio_upper M hd hw (row_pos M w a) (fun i => (hh (vertex i)).2) z u⟩

end Walk
end Visibility
