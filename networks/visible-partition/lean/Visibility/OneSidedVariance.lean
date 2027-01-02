module
public import Visibility.LogJump

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
open Function
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (p : I → FiniteLaw X) (f : (I → X) → ℝ)

def plus (f : (I → X) → ℝ) (i : I) (x : I → X) (a : X) :=
  jump (f x) (f (update x i a)) ^ 2

def inc (i : I) := (pi p).expect fun x => (p i).expect (plus f i x)

theorem exchange_mean (i : I) (F : (I → X) → X → ℝ) :
    (pi p).expect (fun x => (p i).expect (fun a => F (update x i a) (x i))) =
    (pi p).expect (fun x => (p i).expect (F x)) := by
  let q := (pi p).bind fun _ => p i
  let g := fun z : (I → X) × X => F z.1 z.2
  have h : q.expect g = q.expect (fun z => g (exchange i z)) := by
    unfold expect
    refine Fintype.sum_equiv (exchangePerm i) _ _ fun z => ?_
    change ((pi p).weight z.1 * (p i).weight z.2) * _ =
      ((pi p).weight (update z.1 i z.2) * (p i).weight (z.1 i)) * _
    rw [exchange_prob]
    simp [exchangePerm,exchange]
  exact (expect_bind (pi p) (fun _ => p i) (fun z => g (exchange i z))).symm.trans
    (h.symm.trans (expect_bind _ _ _))

omit [Fintype X] [Fintype I] in
theorem plus_split (i : I) (x : I → X) (a : X) :
    (f (update x i a)-f x)^2 = plus f i x a + plus f i (update x i a) (x i) := by
  simp only [plus,jump,update_idem,update_eq_self]
  rcases le_total (f (update x i a)) (f x) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring

theorem one_change (i : I) :
    (pi p).expect (fun x => (p i).covariance (fun a => f (update x i a))
      (fun a => f (update x i a))) ≤ 2*inc p f i := by
  apply (expect_mono _ (fun x => covariance_le _ _ (f x))).trans
  simp only [plus_split,expect_add]
  rw [exchange_mean p i (plus f i),two_mul]
  rfl

theorem jump_average (q : FiniteLaw X) (u v : X → ℝ) :
    jump (q.expect u) (q.expect v) ^ 2 ≤ q.expect (fun i => jump (u i) (v i)^2) := by
  apply le_trans _ (q.sq_expect_le_expect_sq _)
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le
  · rw [← expect_sub]
    exact expect_mono _ fun _ => le_max_left _ _
  · exact expect_nonneg _ fun _ => le_max_right _ _

theorem inc_averaged {i j : I} (h : i ≠ j) : inc p (average p i f) j ≤ inc p f j := by
  unfold inc
  conv_rhs => rw [← average_invariant p i]
  apply expect_mono
  intro x
  unfold average
  rw [swap_expect (p i) (p j)]
  apply expect_mono
  intro a
  unfold plus
  simp_rw [update_comm h.symm]
  exact jump_average _ _ _

theorem variance_aux [Nonempty X] (s : Finset I) (h : OnCoords f s) :
    (pi p).covariance f f ≤ ∑ i ∈ s, 2*inc p f i := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let z := fun _ : I => Classical.arbitrary X
    have he : f = fun _ => f z := funext fun x => h x z (by simp)
    rw [he]
    simp [covariance]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,var_split p i]
    apply add_le_add (one_change _ _ _)
    apply (ih _ (coords_avg p h)).trans
    refine Finset.sum_le_sum fun j hj => ?_
    exact mul_le_mul_of_nonneg_left (inc_averaged p f (fun he => hi (he.symm ▸ hj))) (by norm_num)

theorem variance_iid [Nonempty X] (q : FiniteLaw X) {b : ℝ}
    (h : ∀ x a, (∑ i, plus f i x a) ≤ b) :
    (pi (fun _ : I => q)).covariance f f ≤ 2*b := by
  let P := pi (fun _ : I => q)
  apply (variance_aux (fun _ => q) f Finset.univ
    (fun _ _ he => congrArg f (funext fun i => he i (Finset.mem_univ _)))).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [inc,← expect_fintype_sum]
  apply le_trans _ (P.expect_const b).le
  apply expect_mono
  intro x
  exact (expect_mono q (fun a => h x a)).trans_eq (q.expect_const b)

end NoiseFloor
end Visibility
