module
public import Visibility.Products
public import Astra.ProductChange

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Perturb
open Function
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
    {p q : FiniteLaw L} {D δ : ℝ}

theorem single_change (hp : ∀ i, |p.weight i-q.weight i| ≤ δ)
    (g : L → ℝ) (r : ℝ) (h : ∀ a, |g a-r| ≤ D) :
    |p.expect g - q.expect g| ≤ (Fintype.card L:ℝ)*δ*D := by
  have he : p.expect g - q.expect g = ∑ a, (p.weight a-q.weight a)*(g a-r) := by
    simp only [sub_mul,Finset.sum_sub_distrib]
    change p.expect g - q.expect g = p.expect (fun a => g a-r) - q.expect (fun a => g a-r)
    rw [expect_sub,expect_sub,expect_const,expect_const]; ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hl (a) : |(p.weight a-q.weight a)*(g a-r)| ≤ δ*D := by
    rw [abs_mul]
    exact mul_le_mul (hp a) (h a) (abs_nonneg _) ((abs_nonneg _).trans (hp a))
  rw [mul_assoc]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i

theorem compare_iid_aux [Nonempty L] (hp : ∀ i, |p.weight i-q.weight i| ≤ δ)
    {f : (I → L) → ℝ} (s : Finset I) (hf : Osc f (fun _ => D)) (hs : OnCoords f s) :
    |(pi (fun _ : I => p)).expect f - (pi (fun _ : I => q)).expect f| ≤
      s.card * ((Fintype.card L:ℝ)*δ*D) := by
  let P := fun _ : I => p
  let Q := fun _ : I => q
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ => f (fun _ => Classical.arbitrary L) := by
      funext x
      exact hs _ _ (by simp)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [← average_invariant P i,← average_invariant Q i,Finset.card_insert_of_notMem hi,
      Nat.cast_succ,add_mul,one_mul,add_comm]
    apply (abs_sub_le _ ((pi P).expect (average Q i f)) _).trans
    apply add_le_add _ (ih (osc_avg Q i hf) (coords_avg Q hs))
    rw [← expect_sub]
    apply abs_expect_le
    intro x
    apply single_change hp _ (f x)
    intro a
    simpa only [update_eq_self] using hf x i a (x i)

theorem compare_iid (hp : ∀ i, |p.weight i-q.weight i| ≤ δ)
    {f : (I → L) → ℝ} (hf : Osc f (fun _ => D)) :
    |(pi (fun _ : I => p)).expect f - (pi (fun _ : I => q)).expect f| ≤
      Fintype.card I * ((Fintype.card L:ℝ)*δ*D) := by
  have : Nonempty L := by
    by_contra! he
    have := p.total
    simp at this
  simpa only [Finset.card_univ] using compare_iid_aux hp Finset.univ hf
    (fun x y h => congrArg f (funext fun i => h i (Finset.mem_univ _)))

end Perturb
end Visibility
