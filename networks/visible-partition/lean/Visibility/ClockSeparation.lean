module
public import Visibility.IsolatedNoise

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

variable {J : Type*} [Fintype J] (H : Side L J) {s U : ℝ}


universe v w

theorem uniform_noise (T U : ℝ) (hc : 0 < C) :
    ∃ a k : ℝ, 0 < a ∧ 0 < k ∧
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
    ∀ {J : Type w} [Fintype J] (H : Side L J), reveals H →
    ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ {μ ν : Law L} (hm : M.HasPrior μ) (hn : M.HasPrior ν), Astra.Refines μ ν →
    ∀ s z : ℝ, 0 ≤ s → s ≤ z → z ≤ U →
      StrongNoise a ((z-s)*k) (clockBP M W H ht hm s) (clockBP M W H ht hn z) := by
  obtain ⟨a,ha,h⟩ := empty_interior M T
  let k := exp (-U)*quality L C T a
  have hk : 0 < k := by unfold k quality;positivity
  refine ⟨a/exp T/cutoff L C,k,div_pos (div_pos ha (exp_pos _)) (cutoff_pos _ hc),hk,?_⟩
  intro Y _ W hw J _ H hh t ht ht' μ ν hm hn ho s z hs hz hu f hf x hx hx'
  let v : Children L 0 := Fin.elim0
  obtain ⟨hv,hi⟩ := h t ⟨ht,ht'⟩ v
  have he := isolated_noise M W H ha hc hw hh hf ht ht' hn v hv hi hx hx'
  have hv' := pulse_monotone M W H ht hs hz hu hm hn ho hf
  apply le_trans _ hv'
  unfold k
  rw [← mul_assoc, mul_assoc ((z-s)*exp (-U))]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg (sub_nonneg.mpr hz) (exp_pos _).le)

theorem clock_separation (h : Rich M) (T U : ℝ) (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
    ∀ {J : Type w} [Fintype J] (H : Side L J), reveals H →
    ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ {μ ν : Law L} (hm : M.HasPrior μ) (hn : M.HasPrior ν), Astra.Refines μ ν →
    ∀ s z : ℝ, 0 ≤ s → s ≤ z → z ≤ U →
      let D := gap (clockBP M W H ht hn z) (clockBP M W H ht hm s)
      (z-s)^2 ≤ B*pair D D (entropyPair M) := by
  obtain ⟨a,k,ha,hk,h'⟩ := uniform_noise.{v,w} M T U hc
  obtain ⟨K,hK,he⟩ := noise_square M h ha
  refine ⟨K/k^2,by positivity,?_⟩
  intro Y _ W hw J _ H hh t ht ht' μ ν hm hn ho s z hs hz hu D
  have hv := he _ (mul_nonneg (sub_nonneg.mpr hz) hk.le) _ _
    (bp_order M W H ht hm hn ho hs hz) (h' W hw H hh t ht ht' hm hn ho s z hs hz hu)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rwa [mul_pow] at hv

end Ordered
end Visibility
