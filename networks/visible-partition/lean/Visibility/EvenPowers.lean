module
public import Visibility.ResidualSpectrum
public import Visibility.GaussianPowers

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
variable {I : Type*} [Fintype I]

theorem even_abs (a : ℝ) (j : ℕ) :
    a ^ (evenIndex j+3) = |a| ^ (evenIndex j+3) := by
  rw [show evenIndex j+3=2*(j+2) by unfold evenIndex;omega,pow_mul,pow_mul,sq_abs]

theorem weight_le (j : ℕ) : weight j ≤ 1 := by
  rw [weight,div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) (evenIndex j)]

theorem power_budget {a : ℝ} (ha : |a| < 1) (K : ℕ) :
    ∑ j ∈ Finset.range K, weight j * a^(evenIndex j+3) ≤ 1/(1-|a|) := by
  apply le_trans _ (Quadrature.geom_partial (abs_nonneg a) ha K)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_succ K)) (fun i _ _ => pow_nonneg (abs_nonneg a) i))
  apply Finset.sum_le_sum
  intro j _
  rw [even_abs]
  exact (mul_le_of_le_one_left (by positivity) (weight_le j)).trans
    (pow_le_pow_of_le_one (abs_nonneg _) ha.le (by unfold evenIndex;omega))

def predictedExcess (f : I → ℝ) (K : ℕ) :=
  ∑ j ∈ Finset.range K, weight j * ∑ i, f i^(evenIndex j+3)

theorem excess_low {f : I → ℝ} (hf : ∀ i, |f i| < 1) (K : ℕ) :
    predictedExcess f K ≤ ∑ i, 1/(1-|f i|) := by
  simp only [predictedExcess,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => power_budget (hf i) K

theorem excess_high {f : I → ℝ} {i : I} (hi : 1 ≤ |f i|) (K : ℕ) :
    mass K ≤ predictedExcess f K := by
  apply Finset.sum_le_sum
  intro j _
  apply le_mul_of_one_le_right (weight_pos _).le
  exact ((one_le_pow₀ hi (n := evenIndex j+3)).trans_eq (even_abs (f i) j).symm).trans
    (Finset.single_le_sum (f := fun l => f l^(evenIndex j+3)) (fun _ _ => by rw [even_abs]; positivity) (Finset.mem_univ i))

def baseline {A : Type*} [Fintype A] (P : Mother A) (w : ℕ → ℝ) (K : ℕ) :=
  ∑ j ∈ Finset.range K, weight j * (leading P w)^(evenIndex j+3)

variable {A L : Type*} [Fintype A] [Fintype L] [DecidableEq L] {M : SBM L} {P : Mother A}
    {π : L → A} {w : ℕ → ℝ}

theorem Extension.decompose (h : Extension P M π) (hw : UnitWeight w) :
    ∃ f : L → ℝ, ∀ K, predicted M w K = baseline P w K + predictedExcess f K := by
  obtain ⟨f,hf⟩ := residual_spectrum P M π w hw
  refine ⟨f,fun K => ?_⟩
  rw [predicted,baseline,predictedExcess,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [h.trace_split,hf,mul_add]

end Weighted
end Visibility
