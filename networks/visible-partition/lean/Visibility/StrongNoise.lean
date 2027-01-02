module
public import Visibility.UniformBlend

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable [Nonempty L] [DecidableEq L] {ρ : ℝ} {z u : Msg L}


def StrongNoise (ρ a : ℝ) (μ ν : Law L) :=
  ∀ f : C(Msg L,ℝ), Supported f → ∀ c : ℝ, 0 ≤ c →
    (∀ u, deep ρ u → c ≤ gain noisy u f) → a*c ≤ gap ν μ f

theorem noise_square (h : Rich M) (hp : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℝ), 0 ≤ a → ∀ μ ν : Law L, Astra.Refines μ ν →
      StrongNoise ρ a μ ν → a^2 ≤ K*pair (gap ν μ) (gap ν μ) (entropyPair M) := by
  obtain ⟨c,hc,h⟩ := uniform_blend M h hp
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro a ha μ ν ho hs
  have he (z) (hz : deep ρ z) : a*c ≤ gain noisy z (probeGap M μ ν) := by
    rw [← blend_eval]
    exact hs _ (blend_supported M z) c hc.le (fun u hu => h z u hz hu)
  have hh := hs _ (show Supported (probeGap M μ ν) from M.probe_diff_supported ho)
    (a*c) (mul_nonneg ha hc.le) he
  rw [le_inv_mul_iff₀ hc,← gap_eval_pair]
  linarith only [hh]

omit [Nonempty L] [DecidableEq L] in
theorem fair_gain {J : Type*} [Fintype J] (H : Side L J) (u : Msg L) (f : C(Msg L,ℝ)) :
    gain (MarkFlow.fair W H) u f = 2⁻¹*gain W u f + 2⁻¹*gain H u f := by
  unfold gain
  rw [state_test,state_test,state_test,fair_condition]
  ring

theorem boost_gain (u : Msg L) (hf : Supported f) :
    4⁻¹*gain noisy u f ≤ gain (boost W) u f := by
  rw [boost,fair_gain,fair_gain]
  linarith only [gain_nonnegative (Side.empty L) u hf,gain_nonnegative W u hf]

theorem all_gain {I : Type*} [Fintype I] [Nonempty I] (R : I → Side L Y)
    (u : Msg L) (hf : Supported f) :
    4⁻¹*gain noisy u f ≤ gain (allMarks R) u f := by
  have he := (uniform I).expect_mono fun i => boost_gain (R i) u hf
  rw [expect_const] at he
  apply he.trans_eq
  rw [gain,allMarks,state_test,mixture_condition]
  simp only [gain,state_test,expect_sub,expect_const]

end Ordered
end Visibility
