module
public import Visibility.CycleStatistic
public import Visibility.Contiguity

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Cycles
open Critical
variable {n : ℕ}

def cap (n : ℕ) := ⌊Real.log (n:ℝ) ^ ((1:ℝ)/3)⌋₊

theorem cap_top : Tendsto cap atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

def usable (n K : ℕ) := K+2 ≤ cap n ∧ harmonic K / 2 ≤ gap n K ∧
    remainder K / n ≤ harmonic K

open scoped Classical
def options (n : ℕ) := insert 0 ((Finset.range (cap n)).filter (usable n))

theorem zero_mem (n : ℕ) : 0 ∈ options n := Finset.mem_insert_self _ _

def cutoff (n : ℕ) := (options n).max' ⟨0,zero_mem n⟩

theorem cutoff_spec (n : ℕ) : cutoff n = 0 ∨ usable n (cutoff n) := by
  have h : cutoff n ∈ options n := Finset.max'_mem _ _
  exact (Finset.mem_insert.mp h).imp_right fun h' => (Finset.mem_filter.mp h').2

theorem cutoff_top : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨K,hb,hK⟩ := ((eventually_ge_atTop b).and
    (harmonic_top.eventually (eventually_gt_atTop 0))).exists
  filter_upwards [cap_top.eventually (eventually_ge_atTop (K+2)),
    (gap_lim K).eventually_const_lt (half_lt_self hK),
    (tendsto_natCast_atTop_atTop.const_div_atTop (remainder K)).eventually_lt_const hK]
      with n hn h1 h2
  have h : K ∈ options n := Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn,h1.le,h2.le⟩)
  exact hb.trans (Finset.le_max' _ _ h)

def threshold (n K : ℕ) := ((model.law n 4).expect (stat K) +
    (erased.law n 4).expect (stat K)) / 2

def decideAlt (n : ℕ) (g : Graph n) := threshold n (cutoff n) < stat (cutoff n) g

/-- For every n the rule factors through the ordinary unmarked cycle counts
at lengths 3 through floor((log n)^(1/3)). Each count uses all roots and directions. -/
theorem depends_only (g g' : Graph n)
    (h : ∀ k, k + 3 ≤ cap n → count k g = count k g') :
    decideAlt n g ↔ decideAlt n g' := by
  have he : stat (cutoff n) g = stat (cutoff n) g' := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hs := (cutoff_spec n).imp_right And.left
    rw [h k (by omega)]
  rw [decideAlt,decideAlt,he]

theorem miss_bound {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (F : Ω → ℝ)
    (A : Ω → Prop) {H : ℝ} (hH : 0 < H) (hv : P.covariance F F ≤ 5*H)
    (hm : ∀ g, A g → H/4 ≤ |F g - P.expect F|) : prob P A ≤ 80/H := by
  have hu : prob P A * (H/4)^2 ≤ P.covariance F F := by
    rw [covariance_centered,prob,← expect_mul_right]
    apply expect_mono
    intro g
    rw [← sq,← sq_abs (F g - P.expect F)]
    unfold hit
    split
    · rename_i h
      rw [one_mul]
      exact pow_le_pow_left₀ (by positivity) (hm _ h) _
    · rw [zero_mul]
      exact sq_nonneg _
  rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (H/4)^2)]
  exact (hu.trans hv).trans_eq (by field_simp; ring)

theorem both_bounds : ∀ᶠ n in atTop,
    prob (erased.law n 4) (decideAlt n) ≤ 80 / harmonic (cutoff n) ∧
    prob (model.law n 4) (fun g => ¬ decideAlt n g) ≤ 80 / harmonic (cutoff n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6:ℝ)),
    (harmonic_top.comp cutoff_top).eventually (eventually_gt_atTop 0),
    cutoff_top.eventually (eventually_gt_atTop 0)] with n hn hH hK
  change 0 < harmonic (cutoff n) at hH
  obtain ⟨_,hgap,hr⟩ := (cutoff_spec n).resolve_left (ne_of_gt hK)
  unfold gap at hgap
  constructor
  · apply miss_bound _ (stat (cutoff n)) _ hH
    · exact (var_null hn _).trans (by linarith)
    · intro g hg
      unfold decideAlt threshold at hg
      apply le_trans _ (le_abs_self _)
      linarith
  · apply miss_bound _ (stat (cutoff n)) _ hH
    · exact (var_alt hn _).trans (by linarith)
    · intro g hg
      unfold decideAlt threshold at hg
      apply le_trans _ (neg_le_abs _)
      linarith

theorem short_test :
    Vanishes (observe erased 4) decideAlt ∧
    Vanishes (observe model 4) (fun n g => ¬ decideAlt n g) := by
  have h := (harmonic_top.comp cutoff_top).const_div_atTop 80
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => prob_nonneg _ _) (both_bounds.mono fun _ e => e.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => prob_nonneg _ _) (both_bounds.mono fun _ e => e.2)⟩

end Cycles

namespace Critical

/-- Two communities with intensities 6 and 2 at the critical density, against the
homogeneous graph. Short cycles tell them apart, but no score sees the communities. -/
theorem example_pair :
    (∀ a b, 4 * model.kernel a b = if a = b then 6 else 2) ∧
    (∀ a b, 4 * erased.kernel a b = 4) ∧
    SBM.Coarsest (model.byValue 4) (⊤ : Setoid Bool) ∧
    SBM.Coarsest (model.byBoth 4) (⊤ : Setoid Bool) ∧
    (∀ f, model.prior.expect f = 0 → model.Invisible 4 f) ∧
    ∃ T : Test, (∀ n (g g' : Graph n),
      (∀ k, k+3 ≤ Cycles.cap n → Cycles.count k g = Cycles.count k g') → (T n g ↔ T n g')) ∧
      Vanishes (observe erased 4) T ∧ Vanishes (observe model 4) (fun n g => ¬ T n g) :=
  ⟨actual,null_intensity,coarsest.1,coarsest.2,fun _ => all_centered,
    Cycles.decideAlt,fun _ => Cycles.depends_only,Cycles.short_test⟩

end Critical
end Visibility
