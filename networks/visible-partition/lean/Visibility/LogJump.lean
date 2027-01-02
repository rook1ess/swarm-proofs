module
public import Visibility.StarGradient

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
open Real
variable {s t x C w : ℝ}

def jump (s t : ℝ) := max (t-s) 0
def budget (C : ℝ) := 8 + 4*C*exp (2*C)^2

theorem budget_pos (hc : 1 ≤ C) : 0 < budget C := by
  have : 0 < C := zero_lt_one.trans_le hc
  unfold budget
  positivity

theorem log_sq_linear (hx : 0 ≤ x) : log (1+x)^2 ≤ 4*x := by
  have hp : 0 < 1+x := by positivity
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at h
  have hs : 1 ≤ sqrt (1+x) := one_le_sqrt.mpr (by linarith)
  have hl : 0 ≤ log (1+x) := log_nonneg (by linarith)
  nlinarith only [sq_le_sq₀ hl (by linarith : 0 ≤ 2*(sqrt (1+x)-1)) |>.mpr
    (by linarith),hs,sq_sqrt hp.le]

theorem log_step (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (1+s)*jump (log (1+s)) (log (1+(s+t)))^2 ≤ 4*t ∧
    (1+s)*jump (log (1+s)) (log (1+(s+t)))^2 ≤ t^2 := by
  have hp : 0 < 1+s := by positivity
  have h := log_le_log hp (by linarith : 1+s ≤ 1+(s+t))
  rw [jump,max_eq_left (sub_nonneg.mpr h),← log_div (by positivity) hp.ne',
    show (1+(s+t))/(1+s) = 1+t/(1+s) by field_simp; ring]
  have hx := div_nonneg ht hp.le
  constructor
  · apply (mul_le_mul_of_nonneg_left (log_sq_linear hx) hp.le).trans_eq
    field_simp
  · have he : log (1+t/(1+s)) ≤ t/(1+s) := by
      linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+t/(1+s))]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (log_nonneg (le_add_of_nonneg_right hx)) he 2) hp.le).trans
    field_simp
    nlinarith [mul_nonneg (sq_nonneg t) hs]

theorem small_credit (hc : 1 ≤ C) (hw : 0 < w) (hw' : w ≤ 1) :
    let u := (1-w)/(2*C)
    u ∈ Set.Icc (0:ℝ) 1 ∧ (1-w)^2 ≤ 4*C*credit C w u := by
  intro u
  have hc' := zero_lt_one.trans_le hc
  have hu : u ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hw') (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩
  refine ⟨hu,?_⟩
  have h := log_le_sub_one_of_pos (blend_pos hu hw)
  unfold credit
  have he : (1-w)^2 = 4*C*(-(blend u w-1)-C*u^2) := by
    unfold u blend
    field_simp
    ring
  exact he.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub (neg_le_neg h) le_rfl) (by positivity))

theorem jump_cost (hc : 1 ≤ C) (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 < w)
    (he : t = s-log w) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, (1+s)*jump (log (1+s)) (log (1+t))^2 ≤
      budget C * credit C w u := by
  rcases le_total 1 w with h|h
  · have hl := log_le_log (by positivity : 0 < 1+t)
      (by linarith [log_nonneg h] : 1+t ≤ 1+s)
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [jump,max_eq_right (sub_nonpos.mpr hl),credit,blend]⟩
  have hz := neg_nonneg.mpr (log_nonpos hw.le h)
  subst t
  rw [sub_eq_add_neg s]
  have h₁ := log_step hs hz
  have hp := zero_lt_one.trans_le hc
  rcases le_total (2*C) (-log w) with h₂|h₂
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,h₁.1.trans ?_⟩
    have he : credit C w 1 = -log w-C := by simp [credit,blend]
    rw [he]
    have hb : 8 ≤ budget C := le_add_of_nonneg_right (by positivity)
    exact (by linarith : 4 * -log w ≤ 8*(-log w-C)).trans
      (mul_le_mul_of_nonneg_right hb (by linarith))
  · obtain ⟨hu,hv⟩ := small_credit hc hw h
    let u := (1-w)/(2*C)
    refine ⟨u,hu,h₁.2.trans ?_⟩
    have h₃ : 1/w ≤ exp (2*C) := by
      rw [one_div,← exp_log hw,← exp_neg]
      exact exp_le_exp.mpr h₂
    have h₄ : -log w ≤ exp (2*C)*(1-w) := by
      calc
        _ ≤ 1/w - 1 := by rw [one_div]; linarith [one_sub_inv_le_log_of_pos hw]
        _ = 1/w*(1-w) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr h)
    have hv' : 0 ≤ credit C w u :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hv) (by positivity : 0 < 4*C)
    apply (pow_le_pow_left₀ hz h₄ 2).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    change _ * (4*C*credit C w u) ≤ _
    unfold budget
    linarith only [hv']

end NoiseFloor
end Visibility
