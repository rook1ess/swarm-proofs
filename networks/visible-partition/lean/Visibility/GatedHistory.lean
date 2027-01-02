module
public import Visibility.BatchProjection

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

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    [DecidableEq L] [Nonempty L] (H : Side L Y)

include hd in
theorem gated_graph [NeZero n] {a T : ℝ} (ht : t ≤ T) (hT : 0 < T) (ha : 0 < a)
    (hB : 2*b ≤ B) (h : Band (boost H) a B) :
    Budget (M.network sm (fun s j => (hw s j).2)) (gate (site (boost H) n) hp)
      (networkCost T d b a B (Fintype.card L) * rankCost L / p * n) := by
  refine ⟨edgeBudget M t d b n,fun k => graph_controls M _ hd sm hw,fun Q => ?_⟩
  let C := networkCost T d b a B (Fintype.card L)
  have hb := sm.hpos
  have hc : 0 ≤ C := by unfold C networkCost pairConstant;positivity
  have hs : networkCost t d b a B (Fintype.card L) ≤ C := by
    unfold C networkCost pairConstant;gcongr
  have he := (edge_drift M Q hd sm hw (boost H) ha hB h).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)) (boost_rank Q H)
      (dependence_nonneg _ _ _) (mul_nonneg hc (Nat.cast_nonneg _)))
  rw [gate_excess,gate_gain]
  apply (mul_le_mul_of_nonneg_left he hp.1.le).trans_eq
  unfold C
  have := hp.1;field_simp

include hp in
theorem rare_layers {m : ℕ} {U T : ℝ} (hu : 0 ≤ U) (hD : 0 ≤ D)
    (hg : Budget W V (T/p*n)) (hs : Budget V V D)
    (hm : (m:ℝ)*p ≤ U*n) (hk : (k:ℝ)*p ≤ U*n) :
    let F := later W V m
    let G := ((T+2*U*D)*n)/p
    Budget F V G ∧ Budget (later F V k) V G := by
  have hl : (m:ℝ) ≤ U/p*n := by rw [div_mul_eq_mul_div];exact (le_div_iff₀ hp.1).mpr hm
  have hr : (k:ℝ) ≤ U/p*n := by rw [div_mul_eq_mul_div];exact (le_div_iff₀ hp.1).mpr hk
  have he := budget_layers W V (div_nonneg hu hp.1.le) hD hg hs hl hr
  rw [show (T/p+2*(U/p)*D)*n = (T+2*U*D)*n/p by ring] at he
  exact he

def trialGap {O : Type*} [Fintype O] (R : Side X O) (k : ℕ) :=
  fieldMean P (later (later W R k) R k) V - fieldMean P W V

theorem signal_gate :
    signalVariance P W (gate V hp) = p^2*signalVariance P W V := by
  unfold signalVariance probeRisk fieldMean condition
  simp only [gate_info,expect_mul_left,← mul_sub,mul_pow]

theorem variation_gate (k : ℕ) :
    variation P W (gate V hp) k = p*trialGap P W V (gate V hp) k := by
  simp only [variation,trialGap,fieldMean,condition,gate_info,expect_mul_left,mul_sub]

end MarkFlow
end Visibility
