module
public import Visibility.CycleSignal
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Cycles
open Critical
variable {n : ℕ}

def wt (k : ℕ) : ℝ := 1 / (((k:ℝ)+3)*2^(k+3))
def harmonic (K : ℕ) := ∑ k ∈ Finset.range K, 1 / ((k:ℝ)+3)
def stat (K : ℕ) (g : Graph n) := ∑ k ∈ Finset.range K, wt k * count k g

theorem wt_pos (k : ℕ) : 0 < wt k := by unfold wt; positivity

theorem harmonic_top : Tendsto harmonic atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (3*a))] with K h
  have he : (∑ k ∈ Finset.range K, 1/((k:ℝ)+1)) ≤ 3 * harmonic K := by
    rw [harmonic,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

theorem fraction_lim (m : ℕ) : Tendsto (fun n : ℕ => fraction n m) atTop (𝓝 1) := by
  induction m with
  | zero => simp [fraction]
  | succ m ih =>
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_natCast_atTop_atTop.const_div_atTop (m:ℝ))).mul ih
    rw [sub_zero,one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop m] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le m) hn
    simp only [fraction,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn.le,pow_succ]
    field_simp

def gap (n K : ℕ) := (model.law n 4).expect (stat K) - (erased.law n 4).expect (stat K)

theorem gap_lim (K : ℕ) : Tendsto (fun n => gap n K) atTop (𝓝 (harmonic K)) := by
  have ht : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range K, fraction n (k+3) / ((k:ℝ)+3))
      atTop (𝓝 (harmonic K)) := by
    unfold harmonic
    exact tendsto_finsetSum _ fun k _ => (fraction_lim _).div_const _
  apply ht.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (6:ℝ))] with n hn
  unfold gap stat
  simp only [expect_sum,expect_mul_left,mean_alt hn,mean_null hn,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold wt
  field_simp
  ring

def remainder (K : ℕ) :=
  ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, wt k * wt l * (2*4^(k+3)) * error k l

theorem stat_cov (P : FiniteLaw (Graph n)) (K : ℕ) :
    P.covariance (stat K) (stat K) =
    ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, wt k * wt l * P.covariance (count k) (count l) := by
  have he (g : Graph n) : stat K g * stat K g =
      ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, wt k * wt l * (count k g * count l g) := by
    rw [stat,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [covariance]
  simp only [he,expect_sum,expect_mul_left]
  have h : P.expect (stat K) = ∑ k ∈ Finset.range K, wt k * P.expect (count k) := by
    unfold stat
    simp only [expect_sum,expect_mul_left]
  rw [h,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [covariance]; ring

theorem diag_sum {K k : ℕ} (hk : k ∈ Finset.range K) :
    (∑ l ∈ Finset.range K, wt k * wt l * (2*4^(k+3)) * diag k l) =
      4 * (1 / ((k:ℝ)+3)) := by
  rw [Finset.sum_eq_single_of_mem k hk (fun l _ h => by simp [diag,Ne.symm h])]
  rw [diag,ite_eq_left rfl,wt]
  have he : (4:ℝ)^(k+3) = (2^(k+3):ℝ)^2 := by
    rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [he]
  field_simp
  norm_num

theorem stat_var {L : Type*} [Fintype L] (M : SBM L)
    (hs : safe M 4 n 6) (hn : 6 ≤ (n:ℝ)) (hm : ∀ k : ℕ,
        (M.law n 4).expect (count k) ≤ 2*4^(k+3)) (K : ℕ) :
    (M.law n 4).covariance (stat K) (stat K) ≤ 4*harmonic K + remainder K / n := by
  rw [stat_cov,harmonic,Finset.mul_sum,remainder,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  rw [← diag_sum hk,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  have h : 0 ≤ diag k l + error k l / n := by
    have := error_nonneg k l
    unfold diag
    split <;> positivity
  apply (mul_le_mul_of_nonneg_left ((cov_counts M 4 hs hn k l).trans
    (mul_le_mul_of_nonneg_right (hm k) h)) (mul_pos (wt_pos k) (wt_pos l)).le).trans_eq
  ring

theorem var_alt (hn : 6 ≤ (n:ℝ)) (K : ℕ) :
    (model.law n 4).covariance (stat K) (stat K) ≤ 4*harmonic K + remainder K / n := by
  apply stat_var model (alt_safe hn) hn _ K
  intro k
  rw [mean_alt hn]
  apply (mul_le_of_le_one_left (by positivity) (fraction_le _ _ (by linarith))).trans
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) (k+3)]

theorem var_null (hn : 6 ≤ (n:ℝ)) (K : ℕ) :
    (erased.law n 4).covariance (stat K) (stat K) ≤ 4*harmonic K + remainder K / n := by
  apply stat_var erased (null_safe hn) hn _ K
  intro k
  rw [mean_null hn]
  exact mul_le_mul_of_nonneg_right ((fraction_le _ _ (by linarith)).trans (by norm_num))
    (by positivity)

end Cycles
end Visibility
