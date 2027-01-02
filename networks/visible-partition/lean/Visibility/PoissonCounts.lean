module
public import Visibility.GateCounts

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open DegreeTest
variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (F : Eval X)

theorem positive_gate : ∀ᶠ p : ℝ in 𝓝[>] (0:ℝ), p ∈ Set.Ioo (0:ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

theorem gate_zero : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

def slots (r p : ℝ) := ⌊r/p⌋₊

theorem slots_upper {r : ℝ} (hr : 0 ≤ r) (hp' : 0 < p) :
    (slots r p:ℝ)*p ≤ r := (le_div_iff₀ hp').mp (Nat.floor_le (div_nonneg hr hp'.le))

theorem slots_lower (r : ℝ) (hp' : 0 < p) : r-p ≤ (slots r p:ℝ)*p := by
  have hh := (div_lt_iff₀ hp').mp (Nat.lt_floor_add_one (r/p))
  unfold slots;linarith only [hh]

theorem slots_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun p => (slots r p:ℝ)*p) (𝓝[>] 0) (𝓝 r) := by
  have he := (tendsto_const_nhds (x := r)).sub gate_zero
  rw [sub_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
    (positive_gate.mono fun _ h => slots_lower _ h.1)
    (positive_gate.mono fun _ h => slots_upper hr h.1)

theorem activated_limit (hf : Limited F) {m : ℝ → ℕ} {r : ℝ}
    (hm : Tendsto (fun p => (m p:ℝ)*p) (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun p => activated P W V F p (m p)) (𝓝[>] 0)
      (𝓝 (poissonAverage (values P W V F) r)) := by
  obtain ⟨B,hB,h⟩ := hf
  have hu : DegreeTest.Growth (values P W V F) B := fun k =>
    (abs_expect_le _ fun _ => h _).trans
      (le_mul_of_one_le_right hB (one_le_pow₀ (by norm_num)))
  have hh := ((hu.derivative r).continuousAt.tendsto.comp hm)
  have he := (((Real.continuous_exp.continuousAt.tendsto.comp hm).const_mul (9*B)).mul (hm.mul gate_zero))
  simp only [mul_zero,Function.comp_def] at he
  have hl : Tendsto (fun p => activated P W V F p (m p) -
      poissonAverage (values P W V F) (m p*p)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [positive_gate] with p hp
    rw [Real.norm_eq_abs,mul_assoc (m p:ℝ),← sq]
    exact activated_approx P W V F h hB (Set.Ioo_subset_Icc_self hp) _
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hl.add hh

end MarkFlow
end Visibility
