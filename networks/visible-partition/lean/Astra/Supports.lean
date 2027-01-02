module

public import Astra.Pair

@[expose] public section
noncomputable section
namespace Astra.Comp
open Filter Topology Binary

theorem upper_left {F : ℝ → ℝ} {t a b : ℝ} (h : HasDerivAt F a t) (hab : a < b) :
    ∀ᶠ u in 𝓝[<] t, F t - F u ≤ (t-u)*b := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsLT_le_nhdsNE t)
  filter_upwards [hs.eventually_lt_const hab,eventually_mem_nhdsWithin] with u hu ht
  rw [slope_comm,slope_def_field,div_lt_iff₀ (sub_pos.mpr ht),mul_comm] at hu
  exact hu.le

theorem lower_left {F : ℝ → ℝ} {t a b : ℝ} (h : HasDerivAt F a t) (hab : b < a) :
    ∀ᶠ u in 𝓝[<] t, (t-u)*b ≤ F t - F u := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsLT_le_nhdsNE t)
  filter_upwards [hs.eventually (lt_mem_nhds hab),eventually_mem_nhdsWithin] with u hu ht
  change b < slope F t u at hu
  rw [slope_comm,slope_def_field,lt_div_iff₀ (sub_pos.mpr ht),mul_comm] at hu
  exact hu.le

namespace Side
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L]
  {S : Sym L} {n m : ℕ} [NeZero n] [NeZero m]

def Upper (a : Side) (x : State S n) (t : ℝ) (j : ℕ) (δ : ℝ) :=
  ∃ μ : Law L, Centered μ ∧
    (∀ {Z : Type} [Fintype Z] (D : Direction L Z), S.coupling μ D.law ≤
      n * (a.raw (x.add D) t j - a.raw x t j)) ∧
    ∀ᶠ u in 𝓝[<] t, a.raw x t j - a.raw x u j ≤ (t-u)*(S.Hamiltonian μ + 2*δ)

def Lower (a : Side) (m : ℕ) [NeZero m] (x : State S n) (t : ℝ) (j : ℕ) (δ : ℝ) :=
  ∃ ν : Law L, Centered ν ∧
    (∀ {Z : Type} [Fintype Z] (D : Direction L Z),
      n*(a.smooth m (x.add D) t j - a.smooth m x t j) ≤ S.coupling ν D.law + δ) ∧
    ∀ᶠ u in 𝓝[<] t, (t-u)*(S.Hamiltonian ν - 2*δ) ≤ a.smooth m x t j - a.smooth m x u j

variable (x : State S n) {t δ : ℝ} (j : ℕ)

theorem analytic_upper (ht : 0 < t) (hδ : 0 < δ) : field.Upper x t j δ := by
  let μ := S.selected n x.supply t j
  refine ⟨μ.val,μ.property,fun D => (S.analytic_inc n x.supply ht.le j
    ⟨D.law,D.law_centered⟩).1,?_⟩
  filter_upwards [(lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with u hu hu'
  exact (S.time_bounds (x.supply.noise n j) hu.le (le_of_lt hu')).2.2.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sub_nonneg.mpr (le_of_lt hu')))

theorem graph_upper (s : Small (t/n) S.upper) (hδ : 0 < δ)
    (he : S.enrichSlope (S.padded x.signal j) t - S.Hamiltonian (S.windowLaw x.signal s j) ≤ δ) :
    graph.Upper x t j δ := by
  refine ⟨S.windowLaw x.signal s j,S.avg_centered _,fun D => (S.graph_dir x.signal s D j).ge,?_⟩
  exact upper_left (S.enrich_deriv _ s) (by linarith : S.enrichSlope (S.padded x.signal j) t <
    S.Hamiltonian (S.windowLaw x.signal s j) + 2*δ)

theorem analytic_lower (ht : 0 < t) (hδ : 0 < δ) (hb : S.markBound/m ≤ δ) :
    field.Lower m x t j δ := by
  refine ⟨S.meanStar n m x.supply t j,S.meanStar_centered _ _ _ _ _,?_ ,?_⟩
  · intro Z hZ D
    exact (S.meanFree_mark n m x.supply ht.le j ⟨D.law,D.law_centered⟩).trans
      (add_le_add_right hb _)
  have hp : t - unitRate n < t := sub_lt_self _ (unitRate_pos n)
  filter_upwards [(lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds hp).filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with u hu hh hu'
  have he := S.meanFree_time n m x.supply hu.le (le_of_lt hu') (by linarith) j
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (show S.markBound/m ≤ 2*δ by linarith))
    (sub_nonneg.mpr (le_of_lt hu'))) he

theorem graph_lower (s : Small (t/n) S.upper) (hδ : 0 < δ)
    (he : S.Hamiltonian (S.smoothLaw x.signal s j m) - S.smoothSlope x.signal j m t ≤ δ) :
    graph.Lower m x t j δ := by
  refine ⟨S.smoothLaw x.signal s j m,S.smooth_centered _ _ _ _,?_,?_⟩
  · intro Z hZ D
    have hz := S.smooth_mark x.signal s D j m
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hh := congrArg (fun a : ℝ => n*a) hz
    rw [mul_div_cancel₀ _ hn] at hh
    exact hh.le.trans (le_add_of_nonneg_right hδ.le)
  exact lower_left (S.smooth_deriv _ s j m) (by linarith :
    S.Hamiltonian (S.smoothLaw x.signal s j m) - 2*δ < S.smoothSlope x.signal j m t)

end Side
end Astra.Comp
