module
public import Visibility.GuardedCross
public import Visibility.ProfileRate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] (M : Mother A) (R : Hidden A) {n : ℕ}

theorem frequency_parent (k : ℕ) :
    frequencies M.parent k = M.prior.expect (fun i => pois (M.rate i) k) := by
  unfold frequencies
  simp only [degree_parent]
  rfl

theorem frequency_child (k : ℕ) :
    frequencies (M.child R) k = frequencies M.parent k := by
  rw [frequency_parent,frequencies]
  simp only [degree_child]
  exact (expect_bind M.prior (fun i => ternary (R.r i))
    (fun z => pois (M.rate z.1) k)).trans (by simp)

theorem discrepancy_child (d : Profile n) :
    discrepancy (M.child R) d = discrepancy M.parent d := by
  simp only [discrepancy,err,frequency_child]

theorem pois_score (i : A) (k : ℕ) :
    pois (M.rate i) k = M.score k i * (M.mean^k / k.factorial) := by
  unfold score pois rate
  rw [mul_pow]
  ring

theorem frequency_eq (k : ℕ) :
    frequencies M.parent k = M.partition k * (M.mean^k / k.factorial) := by
  rw [frequency_parent]
  simp only [pois_score,expect_mul_right,partition]

theorem frequency_pos (k : ℕ) : 0 < frequencies M.parent k := by
  rw [M.frequency_eq]
  exact mul_pos (M.partition_pos _) (div_pos (pow_pos M.mean_pos _) (by positivity))

theorem posterior_identity (i : A) (k : ℕ) :
    frequencies M.parent k * (M.posterior k).weight i =
      M.prior.weight i * pois (M.rate i) k := by
  have hh := M.partition_pos k
  rw [frequency_eq,pois_score,posterior]
  dsimp only
  field_simp

theorem posterior_expect (u : A → ℝ) (k : ℕ) :
    frequencies M.parent k * (M.posterior k).expect u =
      M.prior.expect (fun i => pois (M.rate i) k * u i) := by
  simp only [expect,Finset.mul_sum,← mul_assoc,posterior_identity]

theorem posterior_series (u : A → ℝ) :
    HasSum (fun k => frequencies M.parent k * (M.posterior k).expect u) (M.prior.expect u) := by
  simp only [posterior_expect]
  apply expect_series
  intro i
  simpa only [one_mul] using (pois_total (M.rate i)).mul_right (u i)

theorem target_id : target M.parent (fun k => (k:ℝ)) = M.mean^2 := by
  have he (i : A) : rowMean M.parent (fun k => (k:ℝ)) i = M.w i*M.mean := by
    rw [rowMean,degree_parent,pois_expect,(pois_mean _).tsum_eq]
    rfl
  rw [target,funext he,expect_mul_right,sq]
  rfl

theorem target_post (u : A → ℝ) {D : ℝ} (h : ∀ i, |u i| ≤ D) :
    target M.parent (fun k => (M.posterior k).expect u) = M.prior.expect u := by
  have hd : 0 ≤ D := by
    obtain ⟨i⟩ := M.parent.inhabited
    exact (abs_nonneg _).trans (h i)
  have hg : Growth (fun k => (M.posterior k).expect u) D := fun k =>
    (abs_expect_le _ h).trans (le_mul_of_one_le_right hd (one_le_pow₀ (by norm_num)))
  exact (frequency_series _ hg).unique (M.posterior_series u)

end Mother
end Visibility
