module

public import Astra.Concentration

@[expose] public section
noncomputable section
namespace Astra.FiniteLaw
open Function

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable (p : I → FiniteLaw A)

def resample (f : (I → A) → ℝ) (i : I) : ℝ :=
  (pi p).expect fun x => (p i).expect fun a => (f (update x i a)-f x)^2

theorem resample_avg (f : (I → A) → ℝ) {i j : I} (h : j ≠ i) :
    resample p (average p i f) j ≤ resample p f j := by
  unfold resample
  rw [← average_invariant p i (fun x => (p j).expect (fun a => (f (update x j a)-f x)^2))]
  apply expect_mono
  intro x
  unfold average
  rw [swap_expect (p i) (p j)]
  apply expect_mono
  intro b
  rw [← expect_sub]
  simp_rw [update_comm h]
  exact (p i).sq_expect_le_expect_sq _

theorem var_resample_aux (s : Finset I) {f : (I → A) → ℝ} (hs : OnCoords f s) :
    (pi p).covariance f f ≤ ∑ i ∈ s, resample p f i := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨x,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((pi p).total.trans_ne one_ne_zero)
    have he : f = fun _ => f x := funext fun y => hs y x (by simp)
    rw [he]
    simp [covariance]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, var_split p i]
    refine add_le_add (expect_mono _ fun x => covariance_le _ _ (f x)) ?_
    exact (ih (coords_avg p hs)).trans (Finset.sum_le_sum fun j hj =>
      resample_avg p f (fun h => hi (h ▸ hj)))

theorem var_resample (f : (I → A) → ℝ) :
    (pi p).covariance f f ≤ ∑ i, resample p f i :=
  var_resample_aux p Finset.univ (fun _ _ h => congrArg f
    (funext fun i => h i (Finset.mem_univ _)))

end Astra.FiniteLaw
