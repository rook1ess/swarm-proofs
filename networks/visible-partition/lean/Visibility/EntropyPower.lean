module
public import Visibility.PowerAction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable (D E : Dual L) (M : SBM L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)

def entropyPair : PairTest L := ⟨fun z => Λ (M.link z.1 z.2),M.lambda_link_cont⟩

def affinePair (b : ℝ) : PairTest L :=
  1 + (b*(log b-1)) • (1-complement M b)

def oscillation (b : ℝ) (k : ℕ) : PairTest L :=
  (b/(k+1)) • (complement M b ^ (k+2)-complement M b ^ (k+1))

theorem log_series (hb' : 0 < b) {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun k : ℕ => b/(k+1)*(x^(k+2)-x^(k+1)))
      (Λ (b*(1-x)) - (1 + b*(log b-1)*(1-x))) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |x| < 1 by rw [abs_of_nonneg hx.1];exact hx.2)
  convert h.mul_left (-(b*(1-x))) using 1
  · funext k
    rw [pow_succ x (k+1)]
    ring
  · rw [Λ,log_mul hb'.ne' (sub_pos.mpr hx.2).ne']
    ring

theorem remainder_abs {x y c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hx : |x| ≤ b*c^(k+2)) (hy : |y| ≤ b*c^(k+1)) (hb' : 0 ≤ b) {a : ℝ} (ha : 0 ≤ a) :
    |(a/(k+1))*(x-y)| ≤ (2*a*b)*c^k := by
  have hh (i : ℕ) (hi : k ≤ i) : b*c^i ≤ b*c^k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc hc' hi) hb'
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a/(k+1))]
  apply (mul_le_mul (div_le_self ha (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    ((abs_sub _ _).trans (add_le_add (hx.trans (hh _ (by omega))) (hy.trans (hh _ (by omega)))))
    (abs_nonneg _) ha).trans_eq
  ring

include hd hb in
theorem remainder_range (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (z : Msg L × Msg L) :
    complement M b z ∈ Set.Icc (0:ℝ) (1-d/b) := by
  have hp := hd.trans_le hb
  have h := range_mean (column_box M hw z.1) z.2
  rw [column_link] at h
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr h.2),sub_le_sub_left
    (div_le_div_of_nonneg_right h.1 hp.le) _⟩

include hd hb in
theorem oscillation_bound (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (k : ℕ) :
    ‖oscillation M b k‖ ≤ (2*b*1)*(1-d/b)^k := by
  have hp := hd.trans_le hb
  have hc := sub_nonneg.mpr ((div_le_one hp).mpr hb)
  have hc' := sub_le_self (1:ℝ) (div_nonneg hd.le hp.le)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  have h := remainder_range M hd hb hw z
  have he (m : ℕ) : |(complement M b z)^m| ≤ 1*(1-d/b)^m := by
    rw [abs_of_nonneg (pow_nonneg h.1 _),one_mul]
    exact pow_le_pow_left₀ h.1 h.2 _
  rw [Real.norm_eq_abs,oscillation,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.sub_apply,ContinuousMap.pow_apply,ContinuousMap.pow_apply]
  exact remainder_abs hc hc' (he _) (he _) zero_le_one hp.le

include hd hb in
theorem oscillation_sum (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    HasSum (oscillation M b) (entropyPair M-affinePair M b) := by
  have hp := hd.trans_le hb
  have hc := sub_nonneg.mpr ((div_le_one hp).mpr hb)
  have hc' := sub_lt_self (1:ℝ) (div_pos hd hp)
  have hs := Summable.of_norm_bounded
    ((hasSum_geometric_of_lt_one hc hc').summable.mul_left (2*b*1))
    (oscillation_bound M hd hb hw)
  apply hs.hasSum_iff.mpr
  ext z
  have h := remainder_range M hd hb hw z
  have he := log_series hp (x := complement M b z) ⟨h.1,h.2.trans_lt hc'⟩
  rw [← ContinuousMap.tsum_apply hs,ContinuousMap.sub_apply]
  have hz : b*(1-complement M b z) = M.link z.1 z.2 := by
    change b*(1-(1-M.link z.1 z.2/b)) = _
    rw [sub_sub_cancel,mul_div_cancel₀ _ hp.ne']
  rw [hz] at he
  simp only [oscillation,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,
    ContinuousMap.pow_apply]
  exact he.tsum_eq

end ReplicaMetric
end Visibility
