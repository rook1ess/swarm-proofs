module
public import Visibility.StarCompression

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable {t : ℝ} {Y : Type*} [Fintype Y] (M : SBM L) (W : Side L Y)
  {j : ℕ} {μ ν : Law L} {F : (Fin k → L) → ℝ}

variable (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

include hb hr hw

theorem push_test (ht : 0 ≤ t) (hg : Box d b g) (hf : ∀ x, |F x| ≤ 1) (μ ν : Law L) :
    |response M W ht μ ν (listTest hd g F)| ≤
      exp (t*2*b)*(radius (gap μ ν) hd b r*pushRate d b r^k) := by
  rw [response_eval]
  have he := (M.bpValue_sum ht μ (W.kernelTest (listTest hd g F))).sub
    (M.bpValue_sum ht ν (W.kernelTest (listTest hd g F)))
  simp only [← mul_sub] at he
  exact SBM.poisson_transfer ht he (star_compress M W hd hb hr hw hg hf ht μ ν)

theorem push_sheet (ht : 0 ≤ t) (hg : Box d b g) (μ ν : Law L) (k : ℕ) :
    sheet (response M W ht μ ν) hd g k ≤
      exp (t*2*b)*(radius (gap μ ν) hd b r*pushRate d b r^k) := by
  obtain ⟨F,hf,he⟩ := sheet_eq (response M W ht μ ν) hd g k
  rw [he]
  exact (le_abs_self _).trans (push_test M W hd hb hr hw ht hg hf μ ν)

theorem update_lip (ht : 0 ≤ t) (μ ν : Law L) :
    radius (response M W ht μ ν) hd b r ≤ exp (t*2*b)*radius (gap μ ν) hd b r := by
  have hp := radius_nonneg (gap μ ν) hd hb hr
  have hz := div_nonneg hd.le (hd.le.trans hb)
  have hl : pushRate d b r ≤ r := by
    unfold pushRate Mixer.contraction
    nlinarith
  apply radius_le _ hd hb hr
  intro k g hg
  apply (push_sheet M W hd hb hr hw ht hg μ ν k).trans
  rw [← mul_assoc (exp _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (push_pos hd hb hr).le hl k) (by positivity)

end ReplicaMetric
end Visibility
