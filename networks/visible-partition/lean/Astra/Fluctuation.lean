module

public import Astra.Repeated

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw
namespace FiniteLaw
variable {X : Type*} [Fintype X] (p : FiniteLaw X)

theorem absolute_second (f : X → ℝ) :
    p.expect (fun x => |f x|) ≤ Real.sqrt (p.expect (fun x => f x^2)) := by
  have h := p.sq_expect_le_expect_sq (fun x => |f x|)
  simp only [sq_abs] at h
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)

theorem center_bridge (f g : X → ℝ) (h : ∀ x, f x ≤ g x) :
    p.expect (fun x => |f x - p.expect f|) ≤
      p.expect (fun x => |g x - p.expect g|) + 2*(p.expect g - p.expect f) := by
  have he (x : X) :
      |f x - p.expect f| ≤ |g x - p.expect g| + (g x - f x) + (p.expect g - p.expect f) := by
    have ha := abs_sub_le (f x) (g x) (p.expect f)
    have hb := abs_sub_le (g x) (p.expect g) (p.expect f)
    rw [abs_of_nonpos (sub_nonpos.mpr (h x))] at ha
    rw [abs_of_nonneg (sub_nonneg.mpr (p.expect_mono h))] at hb
    linarith
  apply (p.expect_mono he).trans_eq
  rw [expect_add,expect_add,expect_sub,expect_const]
  ring

end FiniteLaw

namespace Signal
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (K : Signal X Y) (R : Signal X Z) (p : FiniteLaw X)

def variance := (p.output K.send).expect (fun y => (K.logMix p y - K.cost p)^2)

def incrementVar := (p.output K.send).expect fun y =>
  (R.cost (p.posterior K.send y) - p.after K.send R.cost)^2

theorem increment_bound :
    K.incrementVar R p ≤ 2*((K.both R).variance p + K.variance p) := by
  let B := K.both R
  let g (y : Y) (z : Z) := R.logMix (p.posterior K.send y) z - p.after K.send R.cost
  let f (v : Y × Z) := (g v.1 v.2)^2
  have hi : K.incrementVar R p ≤ (p.output B.send).expect f := by
    rw [both_expect]
    apply expect_mono
    intro y
    have hh := ((p.posterior K.send y).output R.send).sq_expect_le_expect_sq (g y)
    unfold g at hh
    rw [expect_sub,expect_const] at hh
    exact hh
  let a (v : Y × Z) := B.logMix p v - B.cost p
  let b (y : Y) := K.logMix p y - K.cost p
  have he : (p.output B.send).expect f ≤ (p.output B.send).expect
      (fun v => 2*(a v ^ 2 + b v.1 ^ 2)) := by
    apply Finset.sum_le_sum
    rintro ⟨y,z⟩ _
    by_cases h : (p.output B.send).weight (y,z) = 0
    · rw [h,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ ((p.output B.send).nonneg _)
    have hd : g y z = a (y,z) - b y := by
      unfold g a b B
      rw [K.both_log R p y z h,cost_both]
      ring
    change g y z ^ 2 ≤ 2 * (a (y,z)^2 + b y ^ 2)
    rw [hd]
    nlinarith [sq_nonneg (a (y,z) + b y)]
  have hb : (p.output B.send).expect (fun v => b v.1 ^ 2) = K.variance p := by
    rw [both_expect]
    simp only [expect_const]
    rfl
  refine (hi.trans he).trans_eq ?_
  rw [expect_mul_left,expect_add,hb]; rfl

def fluct := (p.output K.send).expect fun y =>
  |R.cost (p.posterior K.send y) - p.after K.send R.cost|

theorem fluct_bound (k : ℕ) :
    k * K.fluct R p ≤ Real.sqrt (K.incrementVar (R.copies k) p) +
      2*k*(p.after (K.both (R.copies k)).send R.cost - p.after K.send R.cost) := by
  let f (y : Y) := R.cost (p.posterior K.send y)
  let g (y : Y) := (R.copies k).cost (p.posterior K.send y)
  let q := p.output K.send
  have h := q.center_bridge (fun y => k*f y) g
    (fun y => (R.copies_bounds (p.posterior K.send y) k).1)
  have h₁ := q.absolute_second (fun y => g y - q.expect g)
  have h₂ : q.expect g ≤ k*p.after (K.both (R.copies k)).send R.cost := by
    rw [after_both,after,← expect_mul_left]
    exact q.expect_mono fun y => (R.copies_bounds (p.posterior K.send y) k).2
  simp only [expect_mul_left,← mul_sub,abs_mul,Nat.abs_cast] at h
  change k * q.expect (fun y => |f y - q.expect f|) ≤
    Real.sqrt (q.expect (fun y => (g y - q.expect g)^2)) +
      2*k*(p.after (K.both (R.copies k)).send R.cost - q.expect f)
  linarith

theorem fluct_coarse (k : ℕ) :
    k * K.fluct R p ≤ Real.sqrt (2*((K.both (R.copies k)).variance p + K.variance p)) +
      2*k*(p.after (K.both (R.copies k)).send R.cost - p.after K.send R.cost) :=
  (K.fluct_bound R p k).trans (add_le_add_left (Real.sqrt_le_sqrt (K.increment_bound _ p)) _)

end Signal
end Astra
