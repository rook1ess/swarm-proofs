module
public import Visibility.CensusTests
public import Visibility.LinearBP

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable {X : Type*} [Fintype X] (p : FiniteLaw X) (A : X → Dual L) {R : ℝ}

def SmallTests (R : ℝ) :=
  ∀ f : C(Msg L,ℝ), ‖f‖ ≤ 1 → (∀ u v, |f u-f v| ≤ distance₁ u v) →
    p.expect (fun x => (A x f)^2) ≤ R

theorem scale_test (hs : SmallTests p A R) {c : ℝ} (hc : 0 < c)
    (f : C(Msg L,ℝ)) (hf : ‖f‖ ≤ c) (hl : ∀ u v, |f u-f v| ≤ c*distance₁ u v) :
    p.expect (fun x => (A x f)^2) ≤ c^2*R := by
  let l := c⁻¹ • f
  have hh : ‖l‖ ≤ 1 := by
    unfold l
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
    exact (inv_mul_le_iff₀ hc).mpr (by simpa using hf)
  have hv (u v) : |l u-l v| ≤ distance₁ u v := by
    simp only [l,ContinuousMap.smul_apply,smul_eq_mul,← mul_sub,abs_mul,
      abs_of_pos (inv_pos.mpr hc)]
    exact (inv_mul_le_iff₀ hc).mpr (hl u v)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs l hh hv) (sq_nonneg c))
  rw [← expect_mul_left]
  apply expect_mono
  intro x
  rw [← mul_pow,← smul_eq_mul,← map_smul,show c • l = f from smul_inv_smul₀ hc.ne' f]

variable [DecidableEq L]

theorem census_size (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) :
    (Fintype.card (Census L k):ℝ) = (k+1:ℝ)^Fintype.card L := by
  simp [Census]

theorem bucket_risk (hs : SmallTests p A R) (hd : 0 < d) (hb : d ≤ b)
    (hg : Box d b g) (z : Census L k) :
    p.expect (fun x => (A x (listTest hd g (bucket z)))^2) ≤ ((1+2*k)*b)^2*R := by
  have hb' := hd.trans_le hb
  refine scale_test p A hs (by positivity) _ ?_ (listTest_lip hd hg (bucket_mem z))
  exact (listTest_norm hd hb'.le hg (bucket_mem z)).trans
    (le_mul_of_one_le_left hb'.le (le_add_of_nonneg_right (by positivity)))

theorem sheet_risk (hs : SmallTests p A R) (hd : 0 < d) (hb : d ≤ b)
    (hg : Box d b g) (k : ℕ) :
    p.expect (fun x => (sheet (A x) hd g k)^2) ≤
    ((k+1:ℝ)^Fintype.card L)^2*(((1+2*k)*b)^2*R) := by
  have he (x) : sheet (A x) hd g k ^ 2 ≤
      (Fintype.card (Census L k):ℝ) * ∑ z : Census L k, (A x (listTest hd g (bucket z))) ^ 2 := by
    rw [sheet_census]
    exact Pin.abs_sum_bound _
  apply (expect_mono _ he).trans
  rw [expect_mul_left,expect_fintype_sum]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
    bucket_risk p A hs hd hb hg z) (Nat.cast_nonneg _)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,census_size,← mul_assoc,← sq]

end ReplicaMetric
end Visibility
