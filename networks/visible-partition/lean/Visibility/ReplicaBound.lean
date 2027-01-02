module
public import Visibility.Recovery

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

variable {X Y : Type*} [Fintype X] [Fintype Y]

def twice (p : FiniteLaw X) (f : X → X → ℝ) := p.expect fun x => p.expect (f x)

def replicas (p : FiniteLaw X) (K : X → FiniteLaw Y) (f : X → X → ℝ) :=
  (p.output K).expect fun y => twice (p.posterior K y) f

theorem twice_mono (p : FiniteLaw X) {f g : X → X → ℝ} (h : ∀ x z, f x z ≤ g x z) :
    twice p f ≤ twice p g :=
  p.expect_mono fun x => p.expect_mono (h x)

theorem twice_const (p : FiniteLaw X) (a : ℝ) : twice p (fun _ _ => a) = a := by
  simp [twice]

theorem double_bayes (p : FiniteLaw X) (K : X → FiniteLaw Y) (g : Y)
    (f : X → X → ℝ) :
    (p.output K).weight g ^ 2 * twice (p.posterior K g) f =
      twice p (fun x z => (K x).weight g * (K z).weight g * f x z) := by
  simp only [twice,expect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  calc
    _ = ((p.output K).weight g * (p.posterior K g).weight x) *
        ((p.output K).weight g * (p.posterior K g).weight z) * f x z := by ring
    _ = _ := by rw [bayes,bayes]; ring

/-- A truncated second moment bounds a posterior pair event. No lower-tail
estimate for the random normalization, and no lower bound on its atoms, is
needed. -/
theorem truncated (p : FiniteLaw X) (K : X → FiniteLaw Y) (q : FiniteLaw Y)
    (L : X → Y → ℝ) (hr : ∀ x y, (K x).weight y = q.weight y * L x y)
    {f : X → X → ℝ} (hf : ∀ x z, f x z ∈ Set.Icc (0:ℝ) 1) :
    replicas p K f ^ 2 ≤ twice p (fun x z =>
      f x z * q.expect (fun y => L x y * L z y)) := by
  let D := fun y => twice (p.posterior K y) f
  let r := fun y => p.expect fun x => L x y
  have he (y) : (p.output K).weight y = q.weight y * r y := by
    simp only [output,r,hr,expect_mul_left]
  have hm : replicas p K f = q.expect (fun y => r y * D y) := by
    change (p.output K).expect D = _
    simp only [expect,he,mul_assoc]
  have hi (y) : D y ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact (twice_const _ 0).symm.le.trans (twice_mono _ fun x z => (hf x z).1)
    · exact (twice_mono _ fun x z => (hf x z).2).trans_eq (twice_const _ 1)
  have hh (y) : q.weight y * (r y^2 * D y) =
      q.weight y * twice p (fun x z => f x z * (L x y * L z y)) := by
    by_cases h : q.weight y = 0
    · simp [h]
    apply mul_left_cancel₀ h
    have hb := double_bayes p K y f
    rw [he] at hb
    calc
      _ = (q.weight y * r y)^2 * D y := by ring
      _ = _ := by
        unfold D
        rw [hb]
        simp only [hr,twice,← expect_mul_left]
        exact expect_congr _ fun x => expect_congr _ fun z => by ring
  rw [hm]
  apply (q.sq_expect_le_expect_sq _).trans
  calc
    _ ≤ q.expect (fun y => r y^2 * D y) := by
      apply expect_mono
      intro y
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [(hi y).1,(hi y).2]) (sq_nonneg _)
    _ = q.expect (fun y => twice p (fun x z => f x z * (L x y*L z y))) :=
      Finset.sum_congr rfl fun _ _ => hh _
    _ = _ := by
      unfold twice
      rw [swap_expect]
      apply expect_congr
      intro x
      rw [swap_expect]
      exact expect_congr _ fun z => expect_mul_left _ _ _

end Visibility
