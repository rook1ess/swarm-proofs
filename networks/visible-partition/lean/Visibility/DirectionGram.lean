module
public import Visibility.PairMass

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] (M : Mother A) (R S : Hidden A)

def directionTest (k : ℕ) := falling k * (M.effective R k * M.effective S k)
def gram := target M.parent (M.directionTest R S) / M.mean^2

theorem direction_interval (k : ℕ) :
    M.effective R k * M.effective S k ∈ Set.Icc (1/2:ℝ) 1 :=
  (M.effective_active R k).joint (M.effective_active S k)

theorem direction_quad (k : ℕ) : |M.directionTest R S k| ≤ quad k := by
  obtain ⟨hl,hu⟩ := M.direction_interval R S k
  rw [directionTest,abs_of_nonneg (mul_nonneg (falling_nonneg _) (by linarith))]
  exact (mul_le_of_le_one_right (falling_nonneg _) hu).trans (falling_quad k)

theorem direction_growth : Growth (M.directionTest R S) 3 := fun k =>
  (M.direction_quad R S k).trans ((le_abs_self _).trans (quad_growth _))

theorem gram_series :
    HasSum (fun k => M.pairMass k * (M.effective R k * M.effective S k)) (M.gram R S) := by
  unfold gram
  convert (frequency_series M.parent (M.direction_growth R S)).div_const (M.mean^2) using 1
  funext k
  rw [pairMass,directionTest]
  ring

theorem gram_bounds :
    M.gram R S ∈ Set.Icc (M.prior.expect (fun i => M.w i^2)/2)
      (M.prior.expect (fun i => M.w i^2)) := by
  have H := M.gram_series R S
  have J := M.pair_series
  constructor
  · rw [← H.tsum_eq,← (J.div_const 2).tsum_eq]
    apply (J.div_const 2).summable.tsum_le_tsum _ H.summable
    intro k
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (M.direction_interval R S k).1 (M.pair_nonneg _)
  rw [← H.tsum_eq,← J.tsum_eq]
  exact H.summable.tsum_le_tsum
    (fun k => mul_le_of_le_one_right (M.pair_nonneg _) (M.direction_interval R S k).2)
    J.summable

theorem gram_pos : 0 < M.gram R S :=
  (half_pos (M.prior.expect_pos fun i => pow_pos (M.pos i) 2)).trans_le
    (M.gram_bounds R S).1

def amplitude := 1/sqrt (M.gram R R)

theorem amplitude_pos : 0 < M.amplitude R := one_div_pos.mpr (sqrt_pos.mpr (M.gram_pos R R))

theorem amplitude_sq : M.amplitude R ^ 2 * M.gram R R = 1 := by
  have hh := M.gram_pos R R
  rw [amplitude,div_pow,one_pow,sq_sqrt hh.le,one_div,inv_mul_cancel₀ hh.ne']

theorem amplitude_small (hw : ∀ i, 8 ≤ M.w i) : M.amplitude R ≤ 1/4 := by
  have hh : 16 ≤ M.gram R R := by
    apply le_trans _ (M.gram_bounds R R).1
    have h : 64 ≤ M.prior.expect (fun i => M.w i^2) :=
      (M.prior.expect_const 64).symm.trans_le (expect_mono _ fun i => by nlinarith [hw i])
    linarith
  have hs : 4 ≤ sqrt (M.gram R R) := by
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 4) (sqrt_nonneg _),sq_sqrt (M.gram_pos R R).le]
    norm_num;exact hh
  exact one_div_le_one_div_of_le (by norm_num) hs

end Mother
end Visibility
