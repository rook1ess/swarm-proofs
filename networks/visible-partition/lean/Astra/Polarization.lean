module

public import Astra.Order

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter Binary

variable {L : Type*} [Fintype L]

theorem linear_two (x y : ℝ) (c d : L → ℝ) (u : Msg L) :
    linearTest (fun a => x*c a + y*d a) u =
      x*linearTest c u + y*linearTest d u := by
  simp only [linearTest, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

theorem linear_diff (c d : L → ℝ) (u : Msg L) :
    linearTest (fun a => c a-d a) u = linearTest c u - linearTest d u := by
  simp only [linearTest, sub_mul, Finset.sum_sub_distrib]

theorem kl_support {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    Real.log r * x + (1-r)*y ≤ remainder Λ Real.log x y := by
  have h := mul_nonneg (mul_pos hr hy).le (Λ_nonneg (div_pos hx (mul_pos hr hy)))
  have he : r*y*Λ (x/(r*y)) =
      remainder Λ Real.log x y - (Real.log r*x + (1-r)*y) := by
    simp only [remainder,Λ,Real.log_div hx.ne' (mul_pos hr hy).ne',Real.log_mul hr.ne' hy.ne']
    field_simp
    ring
  rw [he] at h
  exact sub_nonneg.mp h

theorem kl_touch {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x/y)*x + (1-x/y)*y = remainder Λ Real.log x y := by
  simp only [remainder,Λ,Real.log_div hx.ne' hy.ne']
  field_simp
  ring

namespace Sym
variable (S : Sym L)

theorem link_linear (u v : Msg L) :
    linearTest (fun a => S.row a v) u = S.link u v := by
  rw [link_rows, linearTest]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

def rem (z u v : Msg L) := remainder Λ Real.log (S.link u v) (S.link z v)

theorem rem_supported (z u : Msg L) : Supported (S.rem z u) := by
  constructor
  · have hc := (S.link_cont_right z).log fun v => (S.link_pos _ _).ne'
    exact ((S.log_link_cont u).sub (S.log_link_cont z)).sub
      (hc.mul ((S.link_cont_right u).sub (S.link_cont_right z)))
  · intro v
    let r := S.link u v / S.link z v
    let c := fun a => Real.log r * S.row a u + (1-r)*S.row a z
    have he (w : Msg L) : linearTest c w = Real.log r * S.link u w + (1-r)*S.link z w := by
      unfold c
      rw [linear_two, S.link_linear, S.link_linear, S.link_comm w u, S.link_comm w z]
    refine ⟨c, (he v).trans (kl_touch (S.link_pos u v) (S.link_pos z v)),fun w => ?_⟩
    rw [he]
    exact kl_support (S.link_pos _ _) (S.link_pos _ _)
      (div_pos (S.link_pos _ _) (S.link_pos _ _))

def tangent (μ : Law L) (z : Msg L) (a : L) :=
  ∫ v, Real.log (S.link z v) * (S.row a v - S.link z v) ∂μ.toMeasure

theorem tangent_eval (μ : Law L) (z u : Msg L) :
    linearTest (S.tangent μ z) u =
      ∫ v, Real.log (S.link z v) * (S.link u v - S.link z v) ∂μ.toMeasure := by
  have hc := (S.link_cont_right z).log fun v => (S.link_pos _ _).ne'
  let f := fun a v => Real.log (S.link z v) * (S.row a v - S.link z v) * u.val a
  have hi (a) : Integrable (f a) μ.toMeasure :=
    compact_int ((hc.mul ((S.row_cont a).sub (S.link_cont_right z))).mul continuous_const)
  have hel (v : Msg L) : (∑ a, f a v) = Real.log (S.link z v)*(S.link u v-S.link z v) := by
    change linearTest (fun a => Real.log (S.link z v) * (S.row a v-S.link z v)) u = _
    rw [show (fun a => Real.log (S.link z v) * (S.row a v-S.link z v)) =
      (fun a => Real.log (S.link z v)*S.row a v + -(Real.log (S.link z v)*S.link z v)) by
        funext a; ring, linear_combo, S.link_linear]
    ring
  rw [show (fun v => Real.log (S.link z v)*(S.link u v - S.link z v)) =
      (fun v => ∑ a, f a v) from funext fun v => (hel v).symm,
    integral_finsetSum _ (fun a _ => hi a)]
  simp only [linearTest, tangent, f, integral_mul_const]

theorem rem_eval (μ : Law L) (z u : Msg L) :
    ∫ v, S.rem z u v ∂μ.toMeasure =
      S.probe μ u - S.probe μ z - linearTest (S.tangent μ z) u := by
  have hc := (S.link_cont_right z).log fun v => (S.link_pos _ _).ne'
  have h₁ : Integrable (fun v => Λ (S.link u v)) μ.toMeasure := compact_int (S.log_link_cont u)
  have h₂ : Integrable (fun v => Λ (S.link z v)) μ.toMeasure := compact_int (S.log_link_cont z)
  have h₃ : Integrable (fun v => Real.log (S.link z v)*(S.link u v-S.link z v)) μ.toMeasure :=
    compact_int (hc.mul ((S.link_cont_right u).sub (S.link_cont_right z)))
  have h₄ : Integrable (fun v => Λ (S.link u v) - Λ (S.link z v)) μ.toMeasure := h₁.sub h₂
  unfold rem remainder
  rw [integral_sub h₄ h₃,integral_sub h₁ h₂,tangent_eval]
  rfl

theorem tangent_zero (μ : Law L) (z : Msg L) : linearTest (S.tangent μ z) z = 0 := by
  rw [tangent_eval]
  simp

theorem probe_diff_supported {μ ν : Law L} (h : Refines μ ν) :
    Supported (fun u => S.probe ν u - S.probe μ u) := by
  refine ⟨(S.probe_cont ν).sub (S.probe_cont μ),fun z => ?_⟩
  let c := fun a => S.tangent ν z a - S.tangent μ z a
  let d := S.probe ν z - S.probe μ z
  refine ⟨fun a => 1*c a + d,?_,?_⟩
  · rw [linear_combo]
    unfold c d
    rw [linear_diff,tangent_zero,tangent_zero]
    ring
  · intro u
    have he := h _ (S.rem_supported z u)
    rw [S.rem_eval,S.rem_eval] at he
    rw [linear_combo]
    unfold c d
    rw [linear_diff]
    linarith

/-- Supermodularity for two possibly different ordered pairs of experiments. -/
theorem polarize {μ ν ξ η : Law L} (h : Refines μ ν) (k : Refines ξ η) :
    S.coupling ξ ν - S.coupling ξ μ ≤ S.coupling η ν - S.coupling η μ := by
  have he := k _ (S.probe_diff_supported h)
  rw [integral_sub (compact_int (S.probe_cont ν)) (compact_int (S.probe_cont μ)),
      integral_sub (compact_int (S.probe_cont ν)) (compact_int (S.probe_cont μ))] at he
  exact he

theorem ordered_square {μ ν : Law L} (h : Refines μ ν ∨ Refines ν μ) :
    2*S.coupling μ ν ≤ S.coupling μ μ + S.coupling ν ν := by
  rcases h with h | h <;> have he := S.polarize h h <;>
    rw [S.coupling_comm ν μ] at he <;> linarith

end Sym
end Astra
