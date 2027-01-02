module
public import Visibility.BernoulliStep

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Real
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℝ} {f : ℕ → ℝ} {C : ℝ}

theorem at_zero (f : ℕ → ℝ) : poissonAverage f 0 = f 0 := by
  rw [pois_expect,tsum_eq_single 0]
  · simp [pois]
  intro k hk
  simp [pois,hk]

/-- A first order comparison for functions that need not be bounded. -/
theorem bernoulli_sum (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hf : Growth f C) (s : Finset I) :
    |(coins p).expect (fun x => f (tally s x)) - poissonAverage f (∑ i ∈ s, p i)| ≤
      9*C*exp (∑ i ∈ s, p i)*(∑ i ∈ s, p i ^ 2) := by
  induction s using Finset.induction_on generalizing C f with
  | empty => simp [tally,at_zero]
  | @insert i s hi ih =>
    rw [tally_insert hi (hp i),Finset.sum_insert hi,Finset.sum_insert hi,add_comm (p i)]
    apply (abs_sub_le _ (poissonAverage (advance (p i) f) (∑ j ∈ s, p j)) _).trans
    have he := hf.euler (Finset.sum_nonneg (s := s) fun j _ => (hp j).1) le_rfl (hp i).1
    rw [← hf.advance_eq (hp i),abs_sub_comm] at he
    refine (add_le_add (ih (hf.advance_bound (hp i))) he).trans_eq ?_
    rw [Real.exp_add]
    ring

theorem tally_power (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) {r : ℝ} (hr : 1 ≤ r) (s : Finset I) :
    (coins p).expect (fun x => r ^ tally s x) ≤ exp ((r-1)*∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => simp [tally]
  | @insert i s hi ih =>
    rw [tally_insert hi (hp i) (fun k => r ^ k),Finset.sum_insert hi,mul_add,Real.exp_add]
    have he (k : ℕ) : advance (p i) (fun l => r^l) k = ((r-1)*p i+1)*r^k := by
      rw [advance,pow_succ];ring
    simp only [he,expect_mul_left]
    have hr' : 0 ≤ r := zero_le_one.trans hr
    exact mul_le_mul (add_one_le_exp _) ih
      (expect_nonneg _ fun _ => pow_nonneg hr' _) (exp_pos _).le

end DegreeTest
end Visibility
