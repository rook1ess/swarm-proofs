module
public import Visibility.OddsContraction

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


include hd hw

theorem odds_interval (w : Children L k) (v a : Msg L) :
    ∃ l h : ℝ, h-l = (1-d/b)^k*(b/d-d/b) ∧ ∀ u, odds M w v a u ∈ Set.Icc l h := by
  induction k with
  | zero => exact ⟨_,_,by rw [pow_zero,one_mul],odds_range M hd hw v a w⟩
  | succ k ih =>
    obtain ⟨l,h,he,hq⟩ := ih (drop w)
    rw [← prepend_drop w]
    refine ⟨_,_,?_,squeeze M hd hw _ _ _ hq (w 0)⟩
    rw [pow_succ',mul_assoc,← he]
    ring

theorem odds_decay (w : Children L k) (v a u z : Msg L) :
    |odds M w v a u - odds M w v a z| ≤ (1-d/b)^k*(b/d-d/b) := by
  obtain ⟨l,h,he,hq⟩ := odds_interval M hd hw w v a
  rw [← he,abs_le]
  exact ⟨by rw [neg_sub];exact sub_le_sub (hq u).1 (hq z).2,
    sub_le_sub (hq u).2 (hq z).1⟩

def cubicConstant (d b ρ : ℝ) :=
  6*(b/d)/(d/b)^2*(b/d-d/b)*ρ⁻¹

theorem path_remainder (hρ : 0 < ρ) (hr : ∀ i, ρ ≤ r.val i)
    (w : Children L k) (v a u : Msg L) :
    |error (row M w v) (row M w a) u| ≤
      cubicConstant d b ρ * (1-d/b)^k * loss M w r v a := by
  obtain ⟨i,_⟩ := SBM.some_pos r
  have hb := hd.trans_le ((hw i i).1.trans (hw i i).2)
  have hp := odds_range M hd hw v a w u
  rw [← quotient_row] at hp
  have hh (j : L) : |row M w v j/row M w a j - quotient (row M w v) (row M w a) u| ≤
      (1-d/b)^k*(b/d-d/b) := by rw [quotient_row];exact odds_decay M hd hw w v a (vertex j) u
  have hδ := (abs_nonneg _).trans (hh i)
  apply (error_bound (row_pos M w v) (row_pos M w a) u (div_pos hd hb)
    (fun j => odds_range M hd hw v a w (vertex j)) hp hh).trans
  apply (mul_le_mul_of_nonneg_left (jensen_compare (row_pos M w v) (row_pos M w a) u hρ hr)
    (mul_nonneg (by positivity) hδ)).trans_eq
  rw [jensen_row,cubicConstant]
  ring

end Walk
end Visibility
