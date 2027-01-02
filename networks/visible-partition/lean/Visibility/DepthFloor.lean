module
public import Visibility.PosteriorGradient

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
open Real
variable {X : Type*} [Fintype X] (P : FiniteLaw X) {V d a : ℝ} {w : X → ℝ}

theorem depth_weight {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) : x * depth x ≤ 1 := by
  have hl := log_le_sub_one_of_pos
    (add_pos_of_pos_of_nonneg one_pos (neg_nonneg.mpr (log_nonpos hx.1.le hx.2)))
  have ht := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hx.1) hx.1.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ hx.1.ne'] at ht
  have he := mul_le_mul_of_nonneg_left hl hx.1.le
  unfold depth
  linarith only [ht,he,hx.1]

theorem depth_mean (hw : ∀ x, w x ∈ Set.Ioc (0:ℝ) 1) (hd : 0 < d)
    (h : d ≤ P.expect w)
    (hv : P.covariance (fun x => depth (w x)) (fun x => depth (w x)) ≤ V) :
    P.expect (fun x => depth (w x)) ≤ (V+2)/d := by
  let f := fun x => depth (w x)
  have he (x) : P.expect f * w x ≤ 2 + (f x-P.expect f)^2 := by
    have hx : w x ≤ 1 := (hw x).2
    have hx' := (hw x).1
    have hh : w x*f x ≤ 1 := depth_weight (hw x)
    nlinarith [sq_nonneg (f x-P.expect f+w x)]
  have hh := P.expect_mono he
  rw [expect_mul_left,expect_add,expect_const] at hh
  change P.covariance f f ≤ _ at hv
  rw [covariance_centered] at hv
  simp only [← sq] at hv
  rw [le_div_iff₀ hd]
  apply (mul_le_mul_of_nonneg_left h
    (P.expect_nonneg (fun x => depth_nonneg (hw x)))).trans
  exact hh.trans (by linarith)

def floorValue (a : ℝ) := exp (-exp a)

theorem floor_pos (a : ℝ) : 0 < floorValue a := exp_pos _

theorem floor_le {x : ℝ} (hx : 0 < x) (he : depth x ≤ a) (hu : x ≤ 1) :
    floorValue a ≤ x := by
  have hp := add_pos_of_pos_of_nonneg one_pos (neg_nonneg.mpr (log_nonpos hx.le hu))
  have h := exp_le_exp.mpr he
  rw [depth,exp_log hp] at h
  exact (exp_le_exp.mpr (by linarith : -exp a ≤ log x)).trans_eq (exp_log hx)

/-- Constants depend only on a lower bound for the unconditional probability,
the desired exceptional mass, and the variance budget. -/
theorem floor_control (hV : 0 ≤ V) (hd : 0 < d) (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type*) [Fintype Y] (Q : FiniteLaw Y) (u v : Y → ℝ),
      (∀ x, u x ∈ Set.Ioc (0:ℝ) 1) → d ≤ Q.expect u →
      Q.covariance (fun x => depth (u x)) (fun x => depth (u x)) ≤ V →
      (∀ x, v x ∈ Set.Icc (0:ℝ) 1) → (∀ x, v x*u x ≤ η) → Q.expect v ≤ a := by
  let D := (V+2)/d
  have hD : 0 < D := by unfold D; positivity
  let U := D/(a/2)
  have hU : 0 < U := div_pos hD (half_pos ha)
  refine ⟨a/2*floorValue U,mul_pos (half_pos ha) (floor_pos _),?_⟩
  intro Y inst Q u v hu hm hv he hs
  have hc : Q.expect (fun x => depth (u x)) ≤ D := depth_mean Q hu hd hm hv
  have hh (x) : v x ≤ a/2 + depth (u x)/U := by
    by_cases hx : depth (u x) ≤ U
    · have hl := floor_le (hu x).1 hx (hu x).2
      have hp := (mul_le_mul_of_nonneg_left hl (he x).1).trans (hs x)
      exact (le_of_mul_le_mul_right hp (floor_pos _)).trans
        (le_add_of_nonneg_right (div_nonneg (depth_nonneg (hu x)) hU.le))
    · exact (he x).2.trans (le_add_of_nonneg_of_le (half_pos ha).le
        ((one_le_div hU).mpr (le_of_not_ge hx)))
  apply (Q.expect_mono hh).trans
  rw [expect_add,expect_const,expect_div]
  have hd' : D/U = a/2 := by unfold U; field_simp
  exact (add_le_add le_rfl ((div_le_div_of_nonneg_right hc hU.le).trans_eq hd')).trans_eq
    (add_halves a)

end NoiseFloor
end Visibility
