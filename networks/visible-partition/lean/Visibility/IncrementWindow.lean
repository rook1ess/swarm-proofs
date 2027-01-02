module
public import Astra.FiniteLaw

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-- A one-sided comparison over a proportional range of sample sizes. -/
def Window (a b : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∃ l r : ℕ, n ≤ 2*l ∧ l ≤ n ∧ r ≤ 3*n ∧ η*n ≤ (r:ℝ)-l ∧
      ∀ k : ℕ, l ≤ k → k < r → b n ≤ a k + ε

theorem Window.bound {a b D : ℕ → ℝ} {ε : ℝ} (w : Window a b ε) (hε : 0 < ε)
    (hd : Tendsto (fun n => D n / n) atTop (𝓝 0))
    (ha : ∀ᶠ k : ℕ in atTop, a k + (D (k+1) - D k) ≤ ε) :
    ∀ᶠ n in atTop, b n ≤ 3*ε := by
  obtain ⟨η,hη,hw⟩ := w
  let δ := η*ε/4
  have hp : 0 < δ := by unfold δ; positivity
  have he : ∀ᶠ k in atTop, |D k| ≤ δ*k := by
    filter_upwards [eventually_gt_atTop (0:ℕ),(Metric.tendsto_nhds.mp hd) δ hp] with k hk he
    have hc : |(k:ℝ)| = (k:ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    rw [Real.dist_eq,sub_zero,abs_div,hc] at he
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hk)).mp he).le
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ha.and he)
  filter_upwards [hw,eventually_ge_atTop (2*K),eventually_gt_atTop (0:ℕ)] with n hn hK' hn'
  obtain ⟨l,r,hl,hl',hr,hlen,h⟩ := hn
  have hlen' : 0 < (r:ℝ)-l := (mul_pos hη (Nat.cast_pos.mpr hn')).trans_le hlen
  have hlr : l < r := Nat.cast_lt (α := ℝ) |>.mp (sub_pos.mp hlen')
  have hsum (k : ℕ) (hk : l ≤ k) (hkr : k ≤ r) :
      D k - D l ≤ ((k:ℝ)-l)*(2*ε-b n) := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),(hK j (by omega)).1,h j hj hkr]
  have hu := (abs_le.mp (hK l (by omega)).2).2
  have hv := (abs_le.mp (hK r (by omega)).2).1
  have hz : (r:ℝ)+l ≤ 4*n := by exact_mod_cast (by omega : r+l ≤ 4*n)
  have hm := mul_le_mul_of_nonneg_left hz hp.le
  have ht := mul_le_mul_of_nonneg_right hlen hε.le
  apply le_of_mul_le_mul_left _ hlen'
  unfold δ at hu hv hm
  linarith only [hu,hv,hm,ht,hsum r hlr.le le_rfl]

theorem sublinear_of_limit {D : ℕ → ℝ} {F : ℝ}
    (hd : Tendsto (fun n => D n / n) atTop (𝓝 F)) (C : ℝ) :
    Tendsto (fun n => (C*(D n-n*F))/n) atTop (𝓝 0) := by
  have h := (hd.sub_const F).const_mul C
  rw [sub_self,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp

end Visibility
