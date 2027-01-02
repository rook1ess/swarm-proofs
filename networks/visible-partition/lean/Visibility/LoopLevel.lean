module
public import Visibility.LoopErrorLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open DegreeTest Cycles Real
variable {L : Type*} [Fintype L]

def evenIndex (j : ℕ) := 2*j+1
def weight (j : ℕ) := 1/(2*((evenIndex j:ℝ)+3))
def mass (K : ℕ) := ∑ j ∈ Finset.range K, weight j

theorem weight_pos (j : ℕ) : 0 < weight j := by unfold weight;positivity

theorem mass_top : Tendsto mass atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [harmonic_top.eventually (eventually_ge_atTop (4*a))] with K h
  have he : harmonic K ≤ 4*mass K := by
    rw [harmonic,mass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    unfold weight evenIndex
    push_cast
    field_simp
    linarith
  linarith

def meanBudget (K n : ℕ) :=
  ∑ i ∈ Finset.range K, weight i*bias K (evenIndex i) n

def varianceBudget (K n : ℕ) :=
  ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, weight i*weight j*
    covarianceError K (evenIndex i) (evenIndex j) n

theorem mean_budget (K : ℕ) : Tendsto (meanBudget K) atTop (𝓝 0) := by
  have hh := tendsto_finsetSum (Finset.range K) fun i _ =>
    (bias_limit K (evenIndex i)).const_mul (weight i)
  simp only [mul_zero,Finset.sum_const_zero] at hh
  exact hh

theorem variance_budget (K : ℕ) : Tendsto (varianceBudget K) atTop (𝓝 0) := by
  have hh := tendsto_finsetSum (Finset.range K) fun i _ =>
    tendsto_finsetSum (Finset.range K) fun j _ =>
      (covariance_limit K (evenIndex i) (evenIndex j)).const_mul (weight i*weight j)
  simp only [mul_zero,Finset.sum_const_zero] at hh
  exact hh

def affordable (K n : ℕ) := K ≤ n ∧ meanBudget K n ≤ 1 ∧ varianceBudget K n ≤ 1

theorem eventually_affordable (K : ℕ) : ∀ᶠ n in atTop, affordable K n := by
  filter_upwards [eventually_ge_atTop K,(mean_budget K).eventually_le_const zero_lt_one,
    (variance_budget K).eventually_le_const zero_lt_one] with n hn he hv
  exact ⟨hn,he,hv⟩

open scoped Classical in
def level (n : ℕ) := Nat.findGreatest (fun K => affordable K n) n

theorem level_top : Tendsto level atTop atTop := by
  classical
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_affordable k] with n hn
  exact Nat.le_findGreatest (P := fun i => affordable i n) hn.1 hn

theorem level_ok : ∀ᶠ n in atTop, affordable (level n) n := by
  classical
  filter_upwards [eventually_affordable 0] with n hn
  exact Nat.findGreatest_spec (P := fun i => affordable i n) (Nat.zero_le n) hn

theorem level_window (M : SBM L) : ∀ᶠ n in atTop, Window M (level n) n := by
  obtain ⟨b,_,hb⟩ := M.bound
  filter_upwards [level_ok,eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop.comp level_top).eventually (eventually_ge_atTop b)]
    with n hn hp hc
  exact ⟨by exact_mod_cast hp,Nat.cast_nonneg _,Nat.cast_le.mpr hn.1,
    fun i j => (hb i j).trans hc⟩

end Weighted
end Visibility
