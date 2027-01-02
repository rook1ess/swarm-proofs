module
public import Visibility.CarrierLaws

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)


open MarkFlow
variable [Nonempty L] {ρ T C U : ℝ} {u : Msg L}

def interiorTest (L : Type*) [Fintype L] : C(Msg L,ℝ) :=
  ⟨fun u => ∏ i, u.val i,continuous_finsetProd _ fun i _ => coord_cont i⟩

omit [Nonempty L] in
theorem interior_nonneg (w : Msg L) : 0 ≤ interiorTest L w :=
  Finset.prod_nonneg fun i _ => w.property.1 i

omit [Nonempty L] in
theorem interior_lower (hρ : 0 < ρ) (hu : deep ρ u) :
    ρ^(Fintype.card L) ≤ interiorTest L u := by
  have he := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ : L => fun _ => hρ.le) (fun i _ => hu i)
  rwa [Finset.prod_const,Finset.card_univ] at he

theorem interior_mark (hp : 0 < ρ) (hu : deep ρ u) (hc : 0 < C) (hw : MomentBound W C) :
    (ρ/cutoff L C)^(Fintype.card L) / (2*Fintype.card L*C) ≤ W.test (interiorTest L) u := by
  have hh := div_pos hp (cutoff_pos L hc)
  rw [div_le_iff₀' (by positivity)]
  have he := common_average W hw hc.le (fun y => interiorTest L (W.posterior y u))
    (fun _ => interior_nonneg _) (pow_pos hh (Fintype.card L)).le
    (fun y hy => interior_lower hh (positive_posterior W hp hu hc y hy))
  exact he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (weight_min W i u) (interior_nonneg _)) (by positivity))

omit [Nonempty L] in
theorem interior_point (μ : Law L) (h : 0 < Star.eval (interiorTest L) μ) :
    ∃ u ∈ μ.toMeasure.support, Interior u := by
  by_contra! hn
  apply h.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.support_mem_ae (μ := μ.toMeasure)] with w hw
  have he := hn w hw
  unfold Interior at he
  push Not at he
  obtain ⟨i,hi⟩ := he
  exact Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (w.property.1 i))

omit [Nonempty L] in
theorem pulse_interior {Z : Type*} [Fintype Z] (H : Side L Z) (μ : Law L) (hz : 0 ≤ z) :
    exp (-z)*Star.eval (interiorTest L) (W.fuse μ) ≤
      Star.eval (interiorTest L) (pulse W H μ z) := by
  have he := pulse_series W H μ (interiorTest L) hz
  have hm (k : ℕ) : 0 ≤ pois z k*pulseTerms W H μ (interiorTest L) k :=
    mul_nonneg (pois_nonneg hz _) (integral_nonneg (fun u => interior_nonneg u))
  have hv := (he.summable.le_tsum 0 (fun k _ => hm k)).trans_eq he.tsum_eq
  simpa only [pulse_terms_zero,pois,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one] using hv

end Leaf
end Visibility
