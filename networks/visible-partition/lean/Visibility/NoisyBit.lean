module
public import Visibility.SparseInvisible
public import Visibility.PriceConcentration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoisyBit
open Pin Real

variable {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y] {n : ℕ}
  {α β u p t ε B : ℝ} {f : L → ℝ}

def bitSign (y : Bool) : ℝ := if y then 1 else -1
def tilt (z : ℝ) := coin ((1+z)/2)

theorem sign_abs (y : Bool) : |bitSign y| = 1 := by cases y <;> simp [bitSign]

theorem coordinate {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → FiniteLaw X) (i : I) (F : X → ℝ) :
    (pi P).expect (fun z => F (z i)) = (P i).expect F := by
  rw [← average_invariant P i]
  unfold FiniteLaw.average
  simp only [Function.update_self,expect_const]

theorem tilt_range (h : |u| ≤ 1/2) : (1+u)/2 ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

theorem tilt_weight (h : |u| ≤ 1/2) (y : Bool) :
    (tilt u).weight y = (1+bitSign y*u)/2 := by
  have hz := tilt_range h
  cases y <;> simp [tilt,coin,bitSign,clip_eq hz.1.le hz.2.le]; ring

theorem tilt_sign (h : |u| ≤ 1/2) :
    (tilt u).expect bitSign = u := by
  rw [tilt,coin_mean (Set.Ioo_subset_Icc_self (tilt_range h))]
  simp [bitSign]
  ring

theorem fair (y : Bool) : (tilt 0).weight y = 1/2 := by
  rw [tilt_weight (by norm_num)];ring

def Allowed (α : ℝ) (f : L → ℝ) := ∀ a, |α*f a| ≤ 1/2

def test (h : Allowed α f) : Side L Bool where
  kernel a := tilt (α*f a)
  base := tilt 0
  positive a := Side.coin_positive (tilt_range (h a))
  full y := by rw [fair]; norm_num

theorem tilt_mix (P : FiniteLaw X) {g : X → ℝ} (h : ∀ x, |g x| ≤ 1/2) :
    P.output (fun x => tilt (g x)) = tilt (P.expect g) := by
  apply weights_ext
  intro y
  rw [tilt_weight (abs_expect_le _ h)]
  change P.expect (fun x => (tilt (g x)).weight y) = _
  simp only [tilt_weight (h _),expect_div,expect_add,expect_const,expect_mul_left]

theorem tilt_cost (h : |u| ≤ 1/2) :
    KL (tilt u) (tilt 0) ≤ u^2 := by
  have he (y : Bool) : Real.log ((tilt u).weight y / (tilt 0).weight y) ≤ bitSign y*u := by
    have hp : 0 < (tilt u).weight y := Side.coin_positive (tilt_range h) y
    apply (log_le_sub_one_of_pos (div_pos hp (by rw [fair];norm_num : 0 < (tilt 0).weight y))).trans_eq
    rw [fair,tilt_weight h]; ring
  exact (expect_mono (tilt u) he).trans_eq (by rw [expect_mul_right,tilt_sign h,sq])

theorem at_cost (h : Allowed α f) (P : FiniteLaw (Labels n L)) (i : Fin n) :
    ((test h).atLabel i).info P ≤ α^2 * (P.expect fun x => f (x i))^2 := by
  change KL (P.output (fun x => tilt (α*f (x i)))) (tilt 0) ≤ _
  have hh (x : Labels n L) := h (x i)
  rw [tilt_mix P hh]
  apply (tilt_cost (abs_expect_le P hh)).trans_eq
  rw [expect_mul_left,mul_pow]

end NoisyBit
end Visibility
