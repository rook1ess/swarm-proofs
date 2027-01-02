module
public import Visibility.PowerRemainder

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : ℝ} {r : ℕ}
    {p : FiniteLaw X} {q : FiniteLaw Y} {K : X → FiniteLaw Y}

/-- A uniform independent component of a one-coordinate observation. -/
structure Minor (p : FiniteLaw X) (K : X → FiniteLaw Y) (q : FiniteLaw Y) (d : ℝ) : Prop where
  output : p.output K = q
  lower : ∀ x y, d * q.weight y ≤ (K x).weight y

def pulse (r : ℕ) (d x : ℝ) := d*rest r x - r*(x-1)

theorem positive_cost (hd : 0 < d) (hr : 2 ≤ r) (hk : 2 ≤ r*d^2)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (x*y)^r - 1 + pulse r d x + pulse r d y := by
  have h := rest_nonneg r (mul_nonneg hx hy)
  unfold rest at h
  unfold pulse
  linarith only [cross_cost hd hr hk hx hy,h]

theorem pulse_mean {f : X → ℝ} (h : p.expect f = 1) (d : ℝ) (r : ℕ) :
    p.expect (fun x => pulse r d (f x)) = d*(p.expect (fun x => f x ^ r)-1) := by
  simp only [pulse,rest,expect_sub,expect_mul_left,expect_const,h,sub_self,mul_zero,sub_zero]

theorem unit_power {f : X → ℝ} (h : p.expect f = 1) (hf : ∀ x, 0 ≤ f x) (r : ℕ) :
    1 ≤ p.expect (fun x => f x ^ r) := by
  have he := p.expect_nonneg (fun x => rest_nonneg r (hf x))
  simp only [rest,expect_sub,expect_const,expect_mul_left,h,sub_self,mul_zero,sub_zero] at he
  exact sub_nonneg.mp he

theorem Minor.compare (h : Minor p K q d) {F : X → Y → ℝ} (hf : ∀ x y, 0 ≤ F x y) :
    d * p.expect (fun x => q.expect (F x)) ≤ p.expect (fun x => (K x).expect (F x)) := by
  rw [← expect_mul_left]
  apply expect_mono
  intro x
  rw [expect,Finset.mul_sum,expect]
  exact Finset.sum_le_sum fun y _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.lower x y) (hf x y)

theorem Minor.unit (h : Minor p K q d) (hd : 0 < d) (hr : 2 ≤ r) (hk : 2 ≤ r*d^2)
    {f : X → ℝ} {g : Y → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hu : p.expect f = 1) (hv : q.expect g = 1) :
    1 ≤ p.expect (fun x => (K x).expect fun y => (f x*g y)^r) := by
  let a := p.expect (fun x => f x ^ r)
  let b := q.expect (fun y => g y ^ r)
  have ha : 1 ≤ a := unit_power hu hf r
  have hb : 1 ≤ b := unit_power hv hg r
  let F := fun x y => (f x*g y)^r - 1 + pulse r d (f x) + pulse r d (g y)
  have he := h.compare (F := F) fun x y => positive_cost hd hr hk (hf x) (hg y)
  have hq : p.expect (fun x => (K x).expect fun y => pulse r d (g y)) = d*(b-1) := by
    rw [← output_expect,h.output]
    exact pulse_mean hv d r
  have heq : p.expect (fun x => q.expect (F x)) = a*b - 1 + d*(a-1) + d*(b-1) := by
    simp only [F,mul_pow,expect_add,expect_sub,expect_const,expect_mul_left,expect_mul_right,
      pulse_mean hu,pulse_mean hv,a,b]
  rw [heq] at he
  simp only [F,expect_add,expect_sub,expect_const,pulse_mean hu,hq] at he
  change d * (a*b-1+d*(a-1)+d*(b-1)) ≤ _ - 1 + d*(a-1)+d*(b-1) at he
  linarith only [he,mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)),
    mul_nonneg (sq_nonneg d) (sub_nonneg.mpr ha),mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hb)]

end NoiseFloor
end Visibility
