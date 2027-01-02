module
public import Visibility.WindowSize
public import Visibility.PotentialDeficit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Menu
open Pin Grow Astra.Binary
variable {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A]
    (D : Menu L A) (M : SBM L) {m : ℕ} {s : ℕ → ℝ} {t u ε : ℝ}

theorem upper_window (ht : 0 < t) (hu : t < u) (hs : Tendsto s atTop (𝓝 t))
    (hm : 0 < m) (hε : 0 < ε) :
    Window (fun k => D.decision M (oldDensity k u) m k) (fun n => D.decision M (s n) m n) ε := by
  obtain ⟨B,hB,h⟩ := D.coefficients
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  obtain ⟨v,hv,hvu⟩ := exists_between hu
  have hv' := ht.trans hv
  have hD : 0 ≤ D.loss B := by unfold loss; positivity
  obtain ⟨η,hη,hh,he,ha⟩ := Window.choice hv' hD (sub_pos.mpr hvu) hε
  apply Window.forward hη hh
  filter_upwards [SBM.small_eventually (ht.trans hu) hb,hs.eventually_lt_const hv,
    hs.eventually_const_lt ht,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/η))]
    with n hn hvn hs' hn'
  intro k hk hkn
  have : NeZero n := ⟨(Nat.cast_pos.mp hn.1).ne'⟩
  have hk' : (n:ℝ) ≤ k := Nat.cast_le.mpr hk
  have hk'' := hn.1.trans_le hk'
  have ho := old_pos (ht.trans hu) hk''
  have hδ := (div_le_iff₀ hη).mp hn'
  have hrate : s n / n ≤ oldDensity k u / k := by
    rw [old_rate hk'',Nat.cast_succ,div_le_div_iff₀ hn.1 (by positivity)]
    apply (mul_le_mul_of_nonneg_right hvn.le (by positivity : 0 ≤ (k:ℝ)+1)).trans
    linarith only [mul_le_mul_of_nonneg_left hkn hv'.le,mul_le_mul_of_nonneg_left hδ hv'.le,
      mul_le_mul_of_nonneg_right ha hn.1.le]
  have sm : Small (oldDensity k u/k) b := by
    rw [old_rate hk'']
    exact hn.2.reduce (div_pos (ht.trans hu) (by positivity))
      (div_le_div_of_nonneg_left (ht.trans hu).le hn.1 (Nat.cast_le.mpr (by omega)))
  apply (D.compare_size M (fun i j => (hw i j).2) hB.le h hm hs' hk ho hrate sm).trans
  apply add_le_add le_rfl
  rw [← mul_div_assoc,div_le_iff₀ hn.1]
  linarith only [mul_le_mul_of_nonneg_right hkn hD,mul_le_mul_of_nonneg_right he hn.1.le,
    mul_pos hε hn.1]

theorem lower_window (hu : 0 < u) (ht : u < t) (hs : Tendsto s atTop (𝓝 t))
    (hm : 0 < m) (hε : 0 < ε) :
    Window (fun k => -D.decision M (oldDensity k u) m k) (fun n => -D.decision M (s n) m n) ε := by
  obtain ⟨B,hB,h⟩ := D.coefficients
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  obtain ⟨v,hv,hvt⟩ := exists_between ht
  have hv' := hu.trans hv
  have hD : 0 ≤ D.loss B := by unfold loss; positivity
  obtain ⟨η,hη,hh,he,ha⟩ := Window.choice hv' hD (sub_pos.mpr hv) hε
  apply Window.backward hη hh
  have ht' := hu.trans ht
  filter_upwards [SBM.small_eventually (by linarith : 0 < t+1) hb,hs.eventually_const_lt hvt,
    hs.eventually_lt_const (by linarith : t < t+1)] with n hn hsn hsn'
  intro k hk hkn
  have hkk : (n:ℝ) ≤ 2*k := by linarith [mul_le_mul_of_nonneg_right hh hn.1.le]
  have hk' : 0 < (k:ℝ) := by linarith [hn.1]
  have : NeZero k := ⟨(Nat.cast_pos.mp hk').ne'⟩
  have ho := old_pos hu hk'
  have hrate : oldDensity k u / k ≤ s n / n := by
    rw [div_le_div_iff₀ hk' hn.1]
    apply (mul_le_mul_of_nonneg_right (old_lt hu k).le hn.1.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hsn.le hk'.le)
    linarith only [mul_le_mul_of_nonneg_left hkn hv'.le,mul_le_mul_of_nonneg_right ha hn.1.le,
      mul_nonneg (mul_nonneg hη.le hv'.le) hn.1.le]
  have hs' := hv'.trans hsn
  have sm := hn.2.reduce (div_pos hs' hn.1) (div_le_div_of_nonneg_right hsn'.le hn.1.le)
  have hm' := D.compare_size M (fun i j => (hw i j).2) hB.le h hm ho hk hs' hrate sm
  have hl : ((n:ℝ)-k)*(D.loss B/k) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ hk']
    linarith only [mul_le_mul_of_nonneg_right hkn hD,mul_le_mul_of_nonneg_right he hn.1.le,
      mul_le_mul_of_nonneg_left hkk hε.le]
  linarith

end Menu
end Visibility
