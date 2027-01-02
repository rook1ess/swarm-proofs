module
public import Visibility.Products

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

open Function

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

/-- Keep a coordinate with probability 1/2 and otherwise resample independently. -/
def refresh (p : FiniteLaw X) (x : X) : FiniteLaw X where
  weight y := ((if x = y then 1 else 0) + p.weight y) / 2
  nonneg y := div_nonneg (add_nonneg (by split <;> norm_num) (p.nonneg y)) (by norm_num)
  total := by rw [← Finset.sum_div, Finset.sum_add_distrib, p.total]; simp

theorem refresh_mean (p : FiniteLaw X) (x : X) (f : X → ℝ) :
    (refresh p x).expect f = (f x + p.expect f) / 2 := by
  simp only [expect, refresh, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq]

def paired (p : FiniteLaw X) := p.bind (refresh p)

theorem one_refresh (p : FiniteLaw X) (f g : X → ℝ) :
    (p.expect f * p.expect g)^2 ≤
      (paired p).expect (fun z => (f z.1 * g z.2)^2) := by
  apply (overlap_sq p f g).trans_eq
  simp only [paired,expect_bind,refresh_mean,mul_pow,expect_mul_left,
    ← mul_div_assoc, mul_add, expect_div,expect_add,expect_mul_right]

def both (f g : (I → X) → ℝ) (z : I → X × X) :=
  (f (fun i => (z i).1) * g (fun i => (z i).2)) ^ 2

omit [Fintype X] [DecidableEq X] [Fintype I] in
theorem both_update (f g : (I → X) → ℝ) (z : I → X × X) (i : I) (w : X × X) :
    both f g (update z i w) =
    (f (update (fun j => (z j).1) i w.1) * g (update (fun j => (z j).2) i w.2))^2 := by
  have e (r : X × X → X) :
      (fun j => r (update z i w j)) = update (fun j => r (z j)) i (r w) := by
    funext j
    by_cases h : j = i <;> simp [h]
  unfold both
  rw [e Prod.fst,e Prod.snd]

variable (p : I → FiniteLaw X)

private theorem all_aux [Nonempty X] (s : Finset I) (f g : (I → X) → ℝ)
    (hf : OnCoords f s) (hg : OnCoords g s) :
    ((pi p).expect f * (pi p).expect g)^2 ≤
      (pi fun i => paired (p i)).expect (both f g) := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    let z : I → X := fun _ => Classical.arbitrary X
    have h1 : f = fun _ => f z := funext fun x => hf x z (by simp)
    have h2 : g = fun _ => g z := funext fun x => hg x z (by simp)
    rw [h1,h2]
    unfold both
    simp
  | @insert i s _ ih =>
    rw [← average_invariant p i f, ← average_invariant p i g]
    apply (ih _ _ (coords_avg p hf) (coords_avg p hg)).trans
    rw [← average_invariant (fun j => paired (p j)) i (both f g)]
    apply expect_mono
    intro z
    unfold average
    simp only [both_update]
    exact one_refresh (p i) (fun x => f (update (fun j => (z j).1) i x))
      (fun y => g (update (fun j => (z j).2) i y))

def noise (x : I → X) := pi fun i => refresh (p i) (x i)

theorem product_refresh [Nonempty X] (f g : (I → X) → ℝ) :
    ((pi p).expect f * (pi p).expect g)^2 ≤
      (pi p).expect (fun x => (noise p x).expect fun y => (f x * g y)^2) := by
  have h := all_aux p Finset.univ f g (fun _ _ h => congrArg f
    (funext fun i => h i (Finset.mem_univ i))) (fun _ _ h => congrArg g
    (funext fun i => h i (Finset.mem_univ i)))
  unfold paired at h
  rw [expect_paired] at h
  exact h

omit [DecidableEq X] in
theorem affinity (q : FiniteLaw X) (r : X → ℝ) {B : ℝ} (hp : ∀ x, 0 ≤ r x)
    (hm : q.expect r = 1) (hb : q.expect (fun x => r x ^ 2) ≤ B) :
    1 ≤ B * (q.expect (fun x => Real.sqrt (r x)))^2 := by
  let u := fun x => Real.sqrt (r x)
  let v := fun x => Real.sqrt (u x)
  have hu (x) : u x ^ 2 = r x := Real.sq_sqrt (hp x)
  have hv (x) : v x ^ 2 = u x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have e (x) : v x * (v x * u x) = r x := by
    rw [← mul_assoc, ← sq, hv, ← sq, hu]
  have h1 := q.expect_mul_sq_le v (fun x => v x * u x)
  have h2 := q.expect_mul_sq_le u r
  simp only [e, mul_pow, hv, hu, hm, one_pow] at h1
  simp only [hu,hm,one_mul] at h2
  have hz := pow_le_pow_left₀ zero_le_one h1 2
  rw [one_pow,mul_pow,mul_comm] at hz
  exact hz.trans (mul_le_mul_of_nonneg_right (h2.trans hb) (sq_nonneg _))

/-- A dimension-free reverse comparison. The stronger experiment q has bounded
second moment relative to the product p. After half-resampling the reverse
comparison also holds, without a lower bound on the individual atom sizes. -/
theorem reverse_controls [Nonempty X] (q : FiniteLaw (I → X)) (r : (I → X) → ℝ)
    {B : ℝ} (hB : 0 < B) (hp : ∀ x, 0 ≤ r x)
    (hr : ∀ x, q.weight x = (pi p).weight x * r x)
    (hb : (pi p).expect (fun x => r x ^ 2) ≤ B) :
    Controls (q.output (noise p)) (pi p) B := by
  have hw (f : (I → X) → ℝ) :
      q.expect f = (pi p).expect (fun x => r x * f x) := by
    simp only [expect,hr,mul_assoc]
  have hm : (pi p).expect r = 1 := by simpa using (hw (fun _ => 1)).symm
  have h := affinity _ r hp hm hb
  intro f hf
  have ht := product_refresh p (fun x => Real.sqrt (r x)) f
  simp only [mul_pow,Real.sq_sqrt (hp _),expect_mul_left] at ht
  rw [output_expect,hw]
  calc
    _ ≤ B * ((pi p).expect (fun x => Real.sqrt (r x)))^2 * ((pi p).expect f)^2 :=
      le_mul_of_one_le_left (sq_nonneg _) h
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB.le
      apply ht.trans
      exact expect_mono _ fun x => mul_le_mul_of_nonneg_left
        (expect_mono _ fun y => by nlinarith [(hf y).1,(hf y).2]) (hp x)

end Visibility
