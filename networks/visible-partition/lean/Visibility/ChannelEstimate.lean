module
public import Visibility.ChannelProbes

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

theorem small_factor {C : ℝ} (hc : 0 ≤ C) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ C*(m*(2*ε^2)) ≤ 1/2 := by
  have he : 0 < 4*C*m+1 := by positivity
  refine ⟨√(1/(4*C*m+1)),by positivity,?_⟩
  rw [sq_sqrt (by positivity)]
  field_simp
  linarith

theorem absorb_probe {u x y z v C B K : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hc : 0 < C) (hk : 0 ≤ K)
    (hb : C*B ≤ 1/2)
    (h : u + (x+y) ≤ C*(z+v)) (hu : 0 ≤ u)
    {w : ℝ} (hw : 0 ≤ w) (g : v ≤ B*x + K*w) :
    u + (x+y) ≤ 2*C*(1+K)*(z+w) := by
  linarith only [h,hu,hy,mul_le_mul_of_nonneg_right hb hx,
    mul_le_mul_of_nonneg_left g hc.le, mul_nonneg hc.le hw,
    mul_nonneg (mul_nonneg hc.le hk) hz]

theorem probe_sum_nonneg {I : Type*} [Fintype I] (R : I → Side L Bool)
    (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    0 ≤ probeSum M W R sm hu := by
  unfold probeSum markVariance signalVariance probeRisk
  exact Finset.sum_nonneg fun _ _ => add_nonneg (expect_nonneg _ fun _ => sq_nonneg _)
    (expect_nonneg _ fun _ => sq_nonneg _)

universe v

theorem channel_estimate {T : ℝ} (hT : 0 < T)
    (hd : 0 < d) (hl : d < 1) (hb : 1 < b) (hr : 1 < r)
    (hs : tailRate d b r < 1) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    ∃ (S : Finset (L → ℝ)) (R : S → Side L Bool) (C : ℝ), 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
      ∀ sm : Small (t/n) b, ∀ {O : Type v} [Fintype O] (A : Side L O),
      |graphSlope M A t n - M.H (averageLaw M A t n)| +
        (graphDispersion M A t n hd b r +
         radius (errorMap M A ht.le (averageLaw M A t n)) hd b r ^ 2) ≤
      C*(√((1+kappa M A t n)/n) + probeSum M A R sm (fun i j => (hw i j).2)) := by
  obtain ⟨S,C,hS,hc,he⟩ := finite_field_estimate M hT hd (hl.trans hb) hb.le hr hs hw
  obtain ⟨ε,hε,hu⟩ := small_factor hc.le S.card
  obtain ⟨R,K,hK,h⟩ := channel_probes hd hl hb hr.le hS hε
  refine ⟨S,R,2*C*(1+K*32),by positivity,?_⟩
  filter_upwards [he] with m hh
  intro _ v hv hT' sm O _ A
  have h₁ := (hh v hv hT' A).2.2
  have hj (i j) := (hw i j).2
  have hx : 0 ≤ graphDispersion M A v m hd b r :=
    expect_nonneg _ fun _ => expect_nonneg _ fun _ => sq_nonneg _
  exact absorb_probe hx (sq_nonneg _) (sqrt_nonneg _) hc (by positivity : 0 ≤ K*32) hu
    h₁ (abs_nonneg _) (probe_sum_nonneg M A R sm hj) (probe_sum_bound M A hd hS sm hj R hK.le h)

end ReplicaMetric
end Visibility
