module

public import Visibility.BPOperator

@[expose] public section
noncomputable section
namespace Visibility.SBM
open Astra MeasureTheory Filter Astra.Binary

variable {L : Type*} [Fintype L] (S : SBM L)

theorem link_linear (u v : Msg L) :
    linearTest (fun a => S.field a v) u = S.link u v :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem link_comm (u v : Msg L) : S.link u v = S.link v u := by
  simp only [link,field,linearTest,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [S.symmetric b a]; ring

theorem link_cont_right (u : Msg L) : Continuous (S.link u) :=
  S.link_cont.comp (continuous_const.prodMk continuous_id)

theorem log_link_cont (u : Msg L) : Continuous (fun v => Λ (S.link u v)) :=
  S.lambda_link_cont.comp (continuous_const.prodMk continuous_id)

def probe (μ : Law L) (u : Msg L) := ∫ v, Λ (S.link u v) ∂μ.toMeasure

def coupling (μ ν : Law L) := ∫ u, S.probe ν u ∂μ.toMeasure

theorem probe_cont (μ : Law L) : Continuous (S.probe μ) := by
  have hc : Continuous (Function.uncurry (fun u v => Λ (S.link u v))) := S.lambda_link_cont
  have h := continuous_parametric_integral_of_continuous (μ := μ.toMeasure) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

theorem coupling_comm (μ ν : Law L) : S.coupling μ ν = S.coupling ν μ := by
  unfold coupling probe
  rw [← integral_prod _ (compact_int S.lambda_link_cont),integral_prod_symm _
    (compact_int S.lambda_link_cont)]
  exact integral_congr_ae <| Eventually.of_forall fun v =>
    integral_congr_ae <| Eventually.of_forall fun u => congrArg Λ (S.link_comm _ _)

theorem H_coupling (μ : Law L) : S.H μ = S.coupling μ μ / 2 := rfl

def rem (z u v : Msg L) := remainder Λ Real.log (S.link u v) (S.link z v)

theorem rem_supported (z u : Msg L) : Supported (S.rem z u) := by
  constructor
  · have hc := (S.link_cont_right z).log fun v => (S.link_pos _ _).ne'
    exact ((S.log_link_cont u).sub (S.log_link_cont z)).sub
      (hc.mul ((S.link_cont_right u).sub (S.link_cont_right z)))
  · intro v
    let r := S.link u v / S.link z v
    let c := fun a => Real.log r * S.field a u + (1-r)*S.field a z
    have he (w : Msg L) : linearTest c w = Real.log r * S.link u w + (1-r)*S.link z w := by
      unfold c
      rw [linear_two, S.link_linear, S.link_linear, S.link_comm w u, S.link_comm w z]
    refine ⟨c, (he v).trans (kl_touch (S.link_pos u v) (S.link_pos z v)),fun w => ?_⟩
    rw [he]
    exact kl_support (S.link_pos _ _) (S.link_pos _ _)
      (div_pos (S.link_pos _ _) (S.link_pos _ _))

def tangent (μ : Law L) (z : Msg L) (a : L) :=
  ∫ v, Real.log (S.link z v) * (S.field a v - S.link z v) ∂μ.toMeasure

theorem tangent_eval (μ : Law L) (z u : Msg L) :
    linearTest (S.tangent μ z) u =
      ∫ v, Real.log (S.link z v) * (S.link u v - S.link z v) ∂μ.toMeasure := by
  have hc := (S.link_cont_right z).log fun v => (S.link_pos _ _).ne'
  let f := fun a v => Real.log (S.link z v) * (S.field a v - S.link z v) * u.val a
  have hi (a) : Integrable (f a) μ.toMeasure :=
    compact_int ((hc.mul ((S.field_cont a).sub (S.link_cont_right z))).mul continuous_const)
  have hel (v : Msg L) : (∑ a, f a v) = Real.log (S.link z v)*(S.link u v-S.link z v) := by
    change linearTest (fun a => Real.log (S.link z v) * (S.field a v-S.link z v)) u = _
    rw [show (fun a => Real.log (S.link z v) * (S.field a v-S.link z v)) =
      (fun a => Real.log (S.link z v)*S.field a v + -(Real.log (S.link z v)*S.link z v)) by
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

theorem probe_diff_supported {μ ν : Law L} (h : Astra.Refines μ ν) :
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
theorem polarize {μ ν ξ η : Law L} (h : Astra.Refines μ ν) (k : Astra.Refines ξ η) :
    S.coupling ξ ν - S.coupling ξ μ ≤ S.coupling η ν - S.coupling η μ := by
  have he := k _ (S.probe_diff_supported h)
  rw [integral_sub (compact_int (S.probe_cont ν)) (compact_int (S.probe_cont μ)),
      integral_sub (compact_int (S.probe_cont ν)) (compact_int (S.probe_cont μ))] at he
  exact he

theorem ordered_square {μ ν : Law L} (h : Astra.Refines μ ν ∨ Astra.Refines ν μ) :
    2*S.coupling μ ν ≤ S.coupling μ μ + S.coupling ν ν := by
  rcases h with h | h <;> have he := S.polarize h h <;>
    rw [S.coupling_comm ν μ] at he <;> linarith

theorem probe_supported (μ : Law L) : Supported (S.probe μ) := by
  refine ⟨S.probe_cont μ, fun z => ?_⟩
  refine ⟨fun a => 1*S.tangent μ z a + S.probe μ z,?_,?_⟩
  · rw [linear_combo,tangent_zero]; ring
  · intro u
    have h : 0 ≤ ∫ v, S.rem z u v ∂μ.toMeasure := by
      apply integral_nonneg
      intro v
      change 0 ≤ S.rem z u v
      have hh := kl_support (S.link_pos u v) (S.link_pos z v) zero_lt_one
      simpa only [rem,Real.log_one,zero_mul,sub_self,add_zero] using hh
    rw [S.rem_eval] at h
    rw [linear_combo]
    linarith

theorem coupling_mono {μ ν : Law L} (h : Astra.Refines μ ν) (ξ : Law L) :
    S.coupling μ ξ ≤ S.coupling ν ξ := h _ (S.probe_supported ξ)

end Visibility.SBM
