module

public import Astra.Bayes

@[expose] public section
noncomputable section
namespace Astra.FiniteLaw
open Function

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable (p : I → FiniteLaw A)

def exchange (i : I) (z : (I → A) × A) := (update z.1 i z.2, z.1 i)

def exchangePerm (i : I) : Equiv.Perm ((I → A) × A) where
  toFun := exchange i
  invFun := exchange i
  left_inv z := by simp [exchange]
  right_inv z := by simp [exchange]

theorem exchange_prob (i : I) (x : I → A) (a : A) :
    (pi p).weight (update x i a) * (p i).weight (x i) =
      (pi p).weight x * (p i).weight a := by
  simp only [pi]
  rw [← Finset.prod_erase_mul _ (fun j => (p j).weight (update x i a j)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => (p j).weight (x j)) (Finset.mem_univ i), update_self]
  have h : (∏ j ∈ Finset.univ.erase i, (p j).weight (update x i a j)) =
      ∏ j ∈ Finset.univ.erase i, (p j).weight (x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [h]
  ring

def average (i : I) (f : (I → A) → ℝ) (x : I → A) :=
  (p i).expect (fun a => f (update x i a))

theorem average_invariant (i : I) (f : (I → A) → ℝ) :
    (pi p).expect (average p i f) = (pi p).expect f := by
  let r := (pi p).bind (fun _ => p i)
  let g := fun z : (I → A) × A => f z.1
  have h : r.expect (fun z => g (exchange i z)) = r.expect g := by
    unfold expect
    refine Fintype.sum_equiv (exchangePerm i) _ _ fun z => ?_
    change ((pi p).weight z.1 * (p i).weight z.2) * _ =
      ((pi p).weight (update z.1 i z.2) * (p i).weight (z.1 i)) * _
    rw [exchange_prob]
    rfl
  simp only [r, g, expect_bind, exchange, expect_const] at h
  exact h

theorem covariance_le {X : Type*} [Fintype X] (p : FiniteLaw X) (f : X → ℝ) (c : ℝ) :
    p.covariance f f ≤ p.expect (fun x => (f x-c)^2) := by
  have h : p.expect (fun x => (f x-c)^2) =
      p.expect (fun x => f x*f x) - 2*c*p.expect f + c^2 := by
    calc
      _ = p.expect (fun x => f x*f x - 2*c*f x + c^2) := p.expect_congr fun _ => by ring
      _ = _ := by simp
  rw [h, covariance]
  nlinarith [sq_nonneg (p.expect f - c)]

theorem var_split (i : I) (f : (I → A) → ℝ) :
    (pi p).covariance f f =
      (pi p).expect (fun x => (p i).covariance (fun a => f (update x i a))
        (fun a => f (update x i a))) +
      (pi p).covariance (average p i f) (average p i f) := by
  simp only [covariance, expect_sub, average_invariant]
  rw [← average_invariant p i (fun x => f x * f x)]
  unfold average
  ring

def Osc (f : (I → A) → ℝ) (D : I → ℝ) : Prop :=
  ∀ (x : I → A) i a b, |f (update x i a) - f (update x i b)| ≤ D i

def OnCoords (f : (I → A) → ℝ) (s : Finset I) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

variable {f : (I → A) → ℝ} {D : I → ℝ}

omit [Fintype I] in
theorem osc_avg (i : I) (hf : Osc f D) : Osc (average p i f) D := by
  intro x j a b
  unfold average
  rw [← expect_sub]
  apply abs_expect_le
  intro z
  by_cases h : j = i
  · subst j
    simp only [update_idem, sub_self, abs_zero]
    simpa only [sub_self, abs_zero] using hf x i z z
  · rw [update_comm h, update_comm h]
    exact hf _ _ _ _

omit [Fintype I] in
theorem coords_avg {s : Finset I} {i : I} (hf : OnCoords f (insert i s)) :
    OnCoords (average p i f) s := by
  intro x y h
  apply expect_congr
  intro a
  apply hf
  intro j hj
  by_cases h' : j = i
  · simp [h']
  · rw [update_of_ne h',update_of_ne h']
    exact h j ((Finset.mem_insert.mp hj).resolve_left h')

variable [DecidableEq A]

/-- Tensorized variance with a rare-coordinate correction. -/
theorem variance_bound_aux (s : Finset I) (base : I → A) (hf : Osc f D) (hs : OnCoords f s) :
    (pi p).covariance f f ≤ ∑ i ∈ s,
      (p i).expect (fun a => if a = base i then 0 else (D i)^2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ => f base := funext fun x => hs x base (by simp)
    rw [he]
    simp [covariance]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, var_split p i]
    apply add_le_add _ (ih (osc_avg p i hf) (coords_avg p hs))
    apply le_trans _ ((pi p).expect_const _).le
    apply expect_mono
    intro x
    apply (covariance_le _ _ (f (update x i (base i)))).trans
    apply expect_mono
    intro a
    split
    · rename_i ha; simp [ha]
    · exact sq_le_sq.mpr ((hf _ _ _ _).trans (le_abs_self _))

theorem variance_bound (base : I → A) (hf : Osc f D) :
    (pi p).covariance f f ≤ ∑ i,
      (p i).expect (fun a => if a = base i then 0 else (D i)^2) :=
  variance_bound_aux p Finset.univ base hf (fun _ _ h => congrArg f
    (funext fun i => h i (Finset.mem_univ _)))

theorem variance_coarse [Nonempty A] (hf : Osc f D) :
    (pi p).covariance f f ≤ ∑ i, D i ^ 2 := by
  apply (variance_bound p (fun _ => Classical.arbitrary A) hf).trans
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans _ ((p i).expect_const _).le
  apply expect_mono
  intro a
  split
  · exact sq_nonneg _
  · exact le_rfl

end Astra.FiniteLaw
