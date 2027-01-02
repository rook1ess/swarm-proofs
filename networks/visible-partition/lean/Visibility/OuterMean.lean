module
public import Visibility.OuterStar

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open DegreeTest Real
variable {n : ℕ} {b : ℝ} {p : Edge n → ℝ} {w : ℕ → ℝ}

def UnitWeight (w : ℕ → ℝ) := ∀ k, w k ∈ Set.Icc (0:ℝ) 1

theorem UnitWeight.growth (hw : UnitWeight w) : Growth w 1 := by
  intro k
  rw [abs_of_nonneg (hw k).1,one_mul]
  exact (hw k).2.trans (one_le_pow₀ (by norm_num))

theorem UnitWeight.square (hw : UnitWeight w) : UnitWeight (fun k => w k^2) :=
  fun k => ⟨sq_nonneg _,pow_le_one₀ (hw k).1 (hw k).2⟩

def outRate (V : Finset (Fin n)) (p : Edge n → ℝ) (i : Fin n) := ∑ e ∈ outward V i, p e

theorem outRange (h : Sparse p b) (V : Finset (Fin n)) (i : Fin n) :
    outRate V p i ∈ Set.Icc (0:ℝ) b := by
  refine ⟨Finset.sum_nonneg fun e _ => (h.range e).1,?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (outward_star V i)
    (fun e _ _ => (h.range e).1)).trans (h.intensity_range i).2

theorem outGap (h : Sparse p b) (V : Finset (Fin n)) (i : Fin n) :
    |outRate V p i - intensity p i| ≤ V.card*(b/n) := by
  rw [abs_sub_comm,intensity,outRate,← Finset.sum_sdiff_eq_sub (outward_star V i)]
  rw [abs_of_nonneg (Finset.sum_nonneg fun e _ => (h.range e).1)]
  apply (Finset.sum_le_sum fun e _ => (h.range e).2).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (deleted_bound _ _)) (div_nonneg h.nonneg h.pos.le)

def mark (w : ℕ → ℝ) (V : Finset (Fin n)) (i : Fin n) (g : Graph n) :=
  w (tally (outward V i) g)

theorem mark_mean (h : Sparse p b) (hw : UnitWeight w) (V : Finset (Fin n)) (i : Fin n) :
    |(coins p).expect (mark w V i) - poissonAverage w (outRate V p i)| ≤ 9*exp b*b^2/n := by
  apply (bernoulli_sum h.coin_ok hw.growth (outward V i)).trans
  rw [mul_one,mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (outRange h V i).2)
    (by norm_num)) ((Finset.sum_le_sum_of_subset_of_nonneg (outward_star V i)
      (fun _ _ _ => sq_nonneg _)).trans (h.star_square i))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end Weighted
end Visibility
