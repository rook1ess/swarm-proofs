module
public import Visibility.HighCompression

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

universe v
variable {Y : Type*} [Fintype Y] (M : SBM L) (W : Side L Y)
    {μ ν : Law L} {t T ε : ℝ}

theorem transition_limit (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (T : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, exp (T*2*b)*pushRate d b r^k ≤ ε*r^k := by
  have hp := zero_lt_one.trans hr
  have h₁ : 0 < pushRate d b r/r := div_pos (push_pos hd hb hr.le) hp
  have h₂ : pushRate d b r/r < 1 := (div_lt_one hp).mpr (push_less hd hb hr)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h₁.le h₂).const_mul (exp (T*2*b))
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε] with k hk
  rw [div_pow,← mul_div_assoc] at hk
  exact ((div_lt_iff₀ (pow_pos hp k)).mp hk).le

theorem high_orders (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (T : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ k ≥ m, ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ {Z : Type v} [Fintype Z] (R : Side L Z) (μ ν : Law L) (g : L → ℝ), Box d b g →
      sheet (response M R ht μ ν) hd g k ≤ ε * radius (gap μ ν) hd b r * r^k := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (transition_limit hd hb hr T hε)
  refine ⟨m,?_⟩
  intro k hk t ht hst Z _ R μ ν g hg
  apply (push_sheet M R hd hb hr.le hw ht hg μ ν k).trans
  have h := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hst two_pos.le) (hd.le.trans hb)))
    (pow_nonneg (push_pos hd hb hr.le).le k)).trans (hm k hk)
  linarith only [mul_le_mul_of_nonneg_right h (radius_nonneg (gap μ ν) hd hb hr.le)]

theorem sheet_sub (D E : Dual L) (hd : 0 < d) (g : L → ℝ) (k : ℕ) :
    sheet (D-E) hd g k ≤ sheet D hd g k+sheet E hd g k := by
  rw [sheet,sheet,sheet,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => abs_sub (D (atom hd g a)) (E (atom hd g a))

theorem sheet_triangle (D E : Dual L) (hd : 0 < d) (g : L → ℝ) (k : ℕ) :
    sheet (D+E) hd g k ≤ sheet D hd g k+sheet E hd g k := by
  rw [sheet,sheet,sheet,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => abs_add_le (D (atom hd g a)) (E (atom hd g a))

theorem gap_split (ht : 0 ≤ t) (μ ν : Law L) :
    gap μ ν = response M W ht μ ν+(errorMap M W ht μ-errorMap M W ht ν) := by
  unfold gap response update
  abel

end ReplicaMetric
end Visibility
