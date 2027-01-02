module
public import Visibility.OuterMean
public import Visibility.ProductDiff
public import Visibility.SampleAverage

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open DegreeTest Real
variable {n : ℕ} {L : Type*} [Fintype L] {M : SBM L} {w : ℕ → ℝ} {b : ℝ}

def markError (b : ℝ) (s n : ℕ) :=
  9*exp b*b^2/n + 3*exp b*(s*(b/n)+(2*b*sqrt n+b)/n)

theorem row_unit (hw : UnitWeight w) (M : SBM L) (i : L) :
    rowMean M w i ∈ Set.Icc (0:ℝ) 1 := by
  have he := hw.growth.has_sum (M.degree i)
  have ht := pois_total (M.degree i)
  rw [rowMean,← he.tsum_eq]
  constructor
  · exact tsum_nonneg fun _ => mul_nonneg (pois_nonneg (M.degree_pos _).le _) (hw _).1
  exact (he.summable.tsum_le_tsum
    (fun k => mul_le_of_le_one_right (pois_nonneg (M.degree_pos _).le k) (hw k).2)
    ht.summable).trans_eq ht.tsum_eq

theorem point_error (h : Window M b n) (hw : UnitWeight w) (V : Finset (Fin n)) (i : Fin n)
    (x : Labels n L) :
    |(M.channel 1 x).expect (mark w V i) - rowMean M w (x i)| ≤
      9*exp b*b^2/n + 3*exp b*(V.card*(b/n) + |intensity (M.rate 1 x) i-M.degree (x i)|) := by
  let t := outRate V (M.rate 1 x) i
  apply (abs_sub_le _ (poissonAverage w t) _).trans
  apply add_le_add (mark_mean (h.sparse x) hw V i)
  have hl := hw.growth.lip (h.degree_range (x i)) (outRange (h.sparse x) V i)
  rw [mul_one] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left
    ((abs_sub_le _ (intensity (M.rate 1 x) i) _).trans
      (add_le_add (outGap (h.sparse x) V i) le_rfl)) (by positivity))

theorem mark_error (h : Window M b n) (hw : UnitWeight w) (V : Finset (Fin n)) (i : Fin n) :
    (M.iid n).expect (fun x => |(M.channel 1 x).expect (mark w V i) - rowMean M w (x i)|) ≤
      markError b V.card n := by
  apply ((M.iid n).expect_mono (point_error h hw V i)).trans
  simp only [expect_add,expect_const,expect_mul_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (h.intensity_error i)) (by positivity))

end Weighted
end Visibility
