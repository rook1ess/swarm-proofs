module
public import Visibility.DegreeRate
public import Visibility.SampleSeries
public import Visibility.GraphWick

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Listing Real
variable {n : ℕ} {C : ℝ} {L : Type*} [Fintype L] {M : SBM L} {f : ℕ → ℝ}

def quad (k : ℕ) := (k:ℝ)^2+1
def spike (l k : ℕ) : ℝ := if k=l then 1 else 0
def histogramValue (d : Profile n) (k : ℕ) := ∑ i, spike k (d i)
def frequencies (M : SBM L) (k : ℕ) := M.prior.expect (fun i => pois (M.degree i) k)

theorem quad_pos (k : ℕ) : 0 < quad k := by unfold quad; positivity

theorem quad_growth : Growth quad 3 := by
  intro k
  rw [abs_of_pos (quad_pos _)]
  induction k with
  | zero => norm_num [quad]
  | succ k ih =>
    match k with
    | 0 => norm_num [quad]
    | 1 => norm_num [quad]
    | k+2 =>
      unfold quad at *
      rw [pow_succ _ (k+2)]
      push_cast at *
      nlinarith [show 0 ≤ (k:ℝ) by positivity]


theorem quad_series : Summable (fun k => quad k*(1/2:ℝ)^k) := by
  have hr : ‖(1/2:ℝ)‖ < 1 := by norm_num
  simpa only [quad,add_mul,one_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 2 hr).add (summable_geometric_of_norm_lt_one hr)

theorem spike_growth (k : ℕ) : Growth (spike k) ((1/2:ℝ)^k) := by
  intro i
  by_cases hi : i = k
  · subst i
    rw [← mul_pow]
    norm_num [spike]
  rw [spike,ite_eq_right hi,abs_zero]
  positivity

theorem frequency_series (M : SBM L) (h : Growth f C) :
    HasSum (fun k => frequencies M k * f k) (target M f) := by
  have he := expect_series M.prior (f := fun k i => pois (M.degree i) k * f k)
    (g := rowMean M f) (fun i => h.has_sum (M.degree i))
  simp only [expect_mul_right] at he
  exact he

theorem frequency_nonneg (M : SBM L) (k : ℕ) : 0 ≤ frequencies M k :=
  expect_nonneg _ fun _ => pois_nonneg (M.degree_pos _).le _

theorem target_spike (M : SBM L) (l : ℕ) : target M (spike l) = frequencies M l := by
  rw [← (frequency_series M (spike_growth l)).tsum_eq,tsum_eq_single l]
  · simp [spike]
  exact fun k hk => by simp [spike,hk]

theorem histogram_series (d : Profile n) (f : ℕ → ℝ) :
    HasSum (fun k => histogramValue d k*f k) (∑ i, f (d i)) := by
  simp only [histogramValue,Finset.sum_mul]
  apply hasSum_sum
  intro i _
  convert hasSum_ite_eq (d i) (f (d i)) using 1
  funext k
  unfold spike
  by_cases h : k = d i
  · subst k;simp
  simp [h,Ne.symm h]

end DegreeTest
end Visibility
