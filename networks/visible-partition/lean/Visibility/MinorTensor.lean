module
public import Visibility.MinorProduct

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
open Function
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
    {d : ℝ} {r : ℕ}

theorem Minor.power {p : FiniteLaw X} {q : FiniteLaw Y} {K : X → FiniteLaw Y}
    (h : Minor p K q d) (hd : 0 < d) (hr : 2 ≤ r) (hk : 2 ≤ r*d^2)
    {f : X → ℝ} {g : Y → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    (p.expect f * q.expect g)^r ≤
    (p.bind K).expect (fun z => (f z.1*g z.2)^r) := by
  rw [expect_bind]
  have ha := p.expect_nonneg hf
  have hb := q.expect_nonneg hg
  rcases (mul_nonneg ha hb).eq_or_lt with h₀|h₀
  · rw [← h₀,zero_pow (by omega : r ≠ 0)]
    exact expect_nonneg _ fun x => expect_nonneg _ fun y =>
      pow_nonneg (mul_nonneg (hf x) (hg y)) _
  have hp := pos_of_mul_pos_left h₀ hb
  have hq := pos_of_mul_pos_right h₀ ha
  have hh := h.unit hd hr hk (f := fun x => f x/p.expect f) (g := fun y => g y/q.expect g)
    (fun x => div_nonneg (hf x) ha) (fun y => div_nonneg (hg y) hb)
    (by rw [expect_div,div_self hp.ne']) (by rw [expect_div,div_self hq.ne'])
  simp only [div_mul_div_comm,div_pow,expect_div] at hh
  exact (one_le_div (pow_pos h₀ _)).mp hh

def jointPower (r : ℕ) (f : (I → X) → ℝ) (g : (I → Y) → ℝ) (z : I → X × Y) :=
  (f (fun i => (z i).1) * g (fun i => (z i).2))^r

omit [Fintype X] [Fintype Y] [Fintype I] in
theorem split_update (r : ℕ) (f : (I → X) → ℝ) (g : (I → Y) → ℝ)
    (z : I → X × Y) (i : I) (w : X × Y) :
    jointPower r f g (update z i w) =
      (f (update (fun j => (z j).1) i w.1) * g (update (fun j => (z j).2) i w.2))^r := by
  have ef : (fun j => (update z i w j).1) = update (fun j => (z j).1) i w.1 := by
    funext j
    by_cases h : j = i <;> simp [h]
  have eg : (fun j => (update z i w j).2) = update (fun j => (z j).2) i w.2 := by
    funext j
    by_cases h : j = i <;> simp [h]
  unfold jointPower
  rw [ef,eg]

variable [Nonempty X] [Nonempty Y] {p : I → FiniteLaw X} {q : I → FiniteLaw Y}
    {K : I → X → FiniteLaw Y} {f : (I → X) → ℝ} {g : (I → Y) → ℝ}

theorem tensor_aux (h : ∀ i, Minor (p i) (K i) (q i) d)
    (hd : 0 < d) (hr : 2 ≤ r) (hk : 2 ≤ r*d^2) (s : Finset I)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) (hf' : OnCoords f s) (hg' : OnCoords g s) :
    ((pi p).expect f * (pi q).expect g)^r ≤
      (pi fun i => (p i).bind (K i)).expect (jointPower r f g) := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    let u : I → X := fun _ => Classical.arbitrary X
    let v : I → Y := fun _ => Classical.arbitrary Y
    have h₁ : f = fun _ => f u := funext fun x => hf' x u (by simp)
    have h₂ : g = fun _ => g v := funext fun y => hg' y v (by simp)
    rw [h₁,h₂]
    unfold jointPower
    simp
  | @insert i s _ ih =>
    rw [← average_invariant p i f,← average_invariant q i g]
    apply (ih (fun x => expect_nonneg _ fun a => hf (update x i a))
      (fun y => expect_nonneg _ fun b => hg (update y i b))
      (coords_avg p hf') (coords_avg q hg')).trans
    rw [← average_invariant (fun j => (p j).bind (K j)) i (jointPower r f g)]
    apply expect_mono
    intro z
    unfold average
    simp only [split_update]
    exact (h i).power hd hr hk (fun a => hf (update (fun j => (z j).1) i a))
      (fun b => hg (update (fun j => (z j).2) i b))

theorem minor_product (h : ∀ i, Minor (p i) (K i) (q i) d)
    (hd : 0 < d) (hr : 2 ≤ r) (hk : 2 ≤ r*d^2)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    ((pi p).expect f * (pi q).expect g)^r ≤
      (pi p).expect (fun x => (pi fun i => K i (x i)).expect fun y => (f x*g y)^r) := by
  have he := tensor_aux h hd hr hk Finset.univ hf hg
    (fun _ _ e => congrArg f (funext fun i => e i (Finset.mem_univ _)))
    (fun _ _ e => congrArg g (funext fun i => e i (Finset.mem_univ _)))
  rw [expect_paired] at he
  exact he

end NoiseFloor
end Visibility
