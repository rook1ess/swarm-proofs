module
public import Visibility.ModelDiscount
public import Visibility.MetricReduction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open NoFinest Real
variable {A : Type*} [Fintype A] {M : Mother A} {D : ℝ}

theorem family_bound (hs : M.Strong) (hw : ∀ i, M.w i ≤ D)
    (F : Code → Hidden A) {K : ℝ} (hk : 0 < K)
    (hgap : ∀ x y k, diverge x y k → 1 ≤ K*9^k*M.delta (F x) (F y)) :
    MixedBound (fun x => observe (M.child (original hs (F x))) 1) (observe M.parent 1)
      (1/(4*exp (M.shiftCharge D))) := by
  let J : Code → GraphLaw := fun x n => (M.child (reduceSignal hs D n (F x))).law n 1
  have hc := M.mixedCost_pos D
  apply mixed_of_controls (J := J) (mul_pos hc hk).le (exp_pos _)
  filter_upwards [M.large_eventually hw,M.ample_large D,M.discount_small D,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*D^2))] with n hn ha hd hu
  let f := fun x => M.density D (reduceSignal hs D n (F x)) n
  refine ⟨f,M.mixedCost D / M.discount D n,?_,?_,?_,?_⟩
  · intro x
    exact (density_cross hn ha hs hd (F x) (F x)).trans
      (div_le_div_of_nonneg_left hc.le hd.1 (le_add_of_nonneg_left (M.delta_nonneg _ _)))
  · intro x y k he
    apply (density_cross hn ha hs hd (F x) (F y)).trans
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (M.delta_nonneg _ _) hd.1)]
    have hh := mul_le_mul_of_nonneg_left (hgap x y k he) hc.le
    have ht := mul_pos (mul_pos hc hk) (show 0 < (9:ℝ)^k by positivity)
    linarith only [hh,mul_pos ht hd.1]
  · exact fun x => discount_controls hn hs hd hu (F x)
  exact fun x E => power hn ha _ E

theorem metric_coincides (hs : M.Strong) (hw : ∀ i, M.w i ≤ D)
    {F : Code → Hidden A} (hr : ∀ i, Continuous fun t => (F t).r i) {K : ℝ} (hk : 0 < K)
    (hgap : ∀ x y k, diverge x y k → 1 ≤ K*9^k*M.delta (F x) (F y))
    {Y : Type*} [MetricSpace Y] {T : Parameter Y} (hT : Estimable T) :
    ∃ x, T _ (M.child (original hs (F x))) 1 = T _ M.parent 1 := by
  exact coincides (original_cont hs hr) (by positivity)
    (mixed_obstruction (family_bound hs hw F hk hgap)) hT

end Mother
end Visibility
