module
public import Visibility.SparseWindow
public import Visibility.IntervalTests

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Menu
open Pin Grow Astra.Binary
variable {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A]
    (D : Menu L A) (M : SBM L) {s : ℕ → ℝ} {t u ε : ℝ}

theorem sparse_upper_window (ht : 0 < t) (hu : t < u) (hs : Tendsto s atTop (𝓝 t))
    (hε : 0 < ε) :
    SparseWindow (fun m k => D.decision M (oldDensity k u) m k) (fun m n => D.decision M (s n) m n) ε := by
  obtain ⟨B,hB,h⟩ := D.coefficients
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  obtain ⟨v,hv,hvu⟩ := exists_between hu
  have hv' := ht.trans hv
  have hD : 0 ≤ D.loss B := by unfold loss; positivity
  obtain ⟨η,hη,hh,he,ha⟩ := Window.choice hv' hD (sub_pos.mpr hvu) hε
  apply SparseWindow.forward hη hh
  filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),
    size_large.eventually (SBM.small_eventually (ht.trans hu) hb),
    size_large.eventually (hs.eventually_lt_const hv),
    size_large.eventually (hs.eventually_const_lt ht),
    size_large.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/η)))]
    with z hm hn hvn hs' hn'
  rcases z with ⟨m,n⟩
  dsimp only at *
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

theorem sparse_lower_window (hu : 0 < u) (ht : u < t) (hs : Tendsto s atTop (𝓝 t))
    (hε : 0 < ε) :
    SparseWindow (fun m k => -D.decision M (oldDensity k u) m k) (fun m n => -D.decision M (s n) m n) ε := by
  obtain ⟨B,hB,h⟩ := D.coefficients
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  obtain ⟨v,hv,hvt⟩ := exists_between ht
  have hv' := hu.trans hv
  have hD : 0 ≤ D.loss B := by unfold loss; positivity
  obtain ⟨η,hη,hh,he,ha⟩ := Window.choice hv' hD (sub_pos.mpr hv) hε
  apply SparseWindow.backward hη hh
  have ht' := hu.trans ht
  filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),
    size_large.eventually (SBM.small_eventually (by linarith : 0 < t+1) hb),
    size_large.eventually (hs.eventually_const_lt hvt),
    size_large.eventually (hs.eventually_lt_const (by linarith : t < t+1))]
    with z hm hn hsn hsn'
  rcases z with ⟨m,n⟩
  dsimp only at *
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

theorem sparse_test_limit {σ : ℝ} (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    (hu : 0 < u) (hσ : (σ = 1 ∧ t < u) ∨ (σ = -1 ∧ u < t)) (hε : 0 < ε)
    (hz : ∀ μ, M.Maximizes u μ → σ * D.test μ ≤ ε/10) :
    ∀ᶠ z in sparseBudgets, let m := z.1; let n := z.2; σ * M.sampleEval (s n) m n D.test ≤ ε := by
  let δ := ε/10
  have hd : 0 < δ := by unfold δ; positivity
  have he : 0 < 3*δ := by positivity
  obtain ⟨C,hC,h⟩ := M.sparse_sum_penalty hu (g := fun μ => σ * D.test μ - δ)
    ((continuous_const.mul D.test_cont).sub continuous_const)
    (fun μ hμ => sub_nonpos.mpr (hz μ hμ)) hd
  let a := fun m k => σ * D.decision M (oldDensity k u) m k
  let b := fun m n => σ * D.decision M (s n) m n
  let H := fun m k => C * (M.pinnedCost u m k - (k:ℝ)*M.F u)
  have hw : SparseWindow a b (3*δ) := by
    unfold a b
    rcases hσ with ⟨rfl,h'⟩|⟨rfl,h'⟩
    · simpa only [one_mul] using D.sparse_upper_window M ht h' hs he
    · simpa only [neg_one_mul] using D.sparse_lower_window M hu h' hs he
  have hi : ∀ᶠ z in sparseBudgets, a z.1 z.2 + (H z.1 (z.2+1) - H z.1 z.2) ≤ 3*δ := by
    filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),h,
      budget_large.eventually (D.error_eventually M hd),
      size_large.eventually (eventually_gt_atTop (0:ℕ))] with z hm hk hb hk'
    rcases z with ⟨m,k⟩
    dsimp only at *
    rw [SBM.sample_sub,SBM.sample_scale,SBM.sample_const _ _ hm hk'] at hk
    have hx := abs_le.mp (hb k hk' (oldDensity k u))
    unfold a H
    rw [Nat.cast_succ]
    rcases hσ with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith
  have hH : Tendsto (fun z => H z.1 z.2 / z.2) sparseBudgets (𝓝 0) := by
    have hl := ((M.sparse_convergence hu).sub_const (M.F u)).const_mul C
    rw [sub_self,mul_zero] at hl
    apply hl.congr'
    filter_upwards [size_large.eventually (eventually_gt_atTop (0:ℕ))] with z hn
    have : (z.2:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    unfold H
    field_simp
  filter_upwards [hw.bound he hH hi,budget_large.eventually (D.error_eventually M hd),
    size_large.eventually (eventually_gt_atTop (0:ℕ))] with z hn hb hn'
  rcases z with ⟨m,n⟩
  dsimp only at *
  have hx := abs_le.mp (hb n hn' (s n))
  unfold b δ at hn
  unfold δ at hx
  rcases hσ with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith

theorem sparse_upper_test (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t)) (hε : 0 < ε)
    (hr : D.test (M.rightLaw t).val ≤ 0) :
    ∀ᶠ z in sparseBudgets, let m := z.1; let n := z.2; M.sampleEval (s n) m n D.test ≤ ε := by
  obtain ⟨u,hu,hh⟩ := M.near_right ht D.test_cont hr (by positivity : 0 < ε/10)
  simpa only [one_mul] using D.sparse_test_limit M ht hs (ht.trans hu) (σ := 1)
    (Or.inl ⟨rfl,hu⟩) hε (by simpa only [one_mul] using hh)

theorem sparse_lower_test (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t)) (hε : 0 < ε)
    (hl : 0 ≤ D.test (M.leftLaw t).val) :
    ∀ᶠ z in sparseBudgets, let m := z.1; let n := z.2; M.sampleEval (s n) m n (fun μ => -1*D.test μ) ≤ ε := by
  obtain ⟨u,hp,hu,hh⟩ := M.near_left ht (g := fun μ => -1*D.test μ)
    (continuous_const.mul D.test_cont) (by simpa using hl) (by positivity : 0 < ε/10)
  simp only [SBM.sample_scale]
  exact D.sparse_test_limit M ht hs hp (Or.inr ⟨rfl,hu⟩) hε hh

end Menu

namespace SBM
open Pin
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {t ε : ℝ}

theorem sparse_violation_limit (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (i : OrderChecks L) (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, let m := z.1; let n := z.2; M.sampleEval (s n) m n (M.violation t i) ≤ ε := by
  rcases i with i|P|P
  · exact M.sparse_deviation_limit ht hs i hε
  · apply (P.up (P.mean (M.rightLaw t).val)).sparse_upper_test M ht hs hε
    change max (P.mean (M.rightLaw t).val - P.mean (M.rightLaw t).val) 0 ≤ 0
    simp
  · apply (P.down (P.mean (M.leftLaw t).val)).sparse_lower_test M ht hs hε
    change 0 ≤ min (P.mean (M.leftLaw t).val - P.mean (M.leftLaw t).val) 0
    simp

/-- The budget may grow jointly with graph size, provided its relative size vanishes. -/
theorem sparse_posterior_support (ht : 0 < t) :
    ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 t) →
    ∀ g : Law L → ℝ, Continuous g → ∀ B : ℝ, (∀ x ∈ M.between t, g x.val ≤ B) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ z in sparseBudgets, M.sampleEval (s z.2) z.1 z.2 g ≤ B+δ := by
  intro s hs f hf B hB ε hε
  have hz (μ) (h : ∀ i, M.violation t i μ = 0) : f μ - B ≤ 0 := by
    obtain ⟨x,hx,rfl⟩ := M.violation_zero ht μ h
    exact sub_nonpos.mpr (hB x hx)
  obtain ⟨S,C,hC,h⟩ := compact_tests (f := fun μ => f μ - B) (g := M.violation t)
    (hf.sub continuous_const) (M.violation_cont ht) (M.violation_nonneg t) hz (half_pos hε)
  let δ := ε/2/(C*(S.card+1))
  have hd : 0 < δ := by unfold δ; positivity
  have ha : ∀ᶠ z in sparseBudgets, ∀ i ∈ S,
      M.sampleEval (s z.2) z.1 z.2 (M.violation t i) ≤ δ :=
    S.eventually_all.mpr fun i _ => M.sparse_violation_limit ht hs i hd
  filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),
    size_large.eventually (eventually_gt_atTop (0:ℕ)),ha] with z hm hn he
  rcases z with ⟨m,n⟩
  dsimp only at *
  have hb : ∀ μ, f μ ≤ (B+ε/2) + C * ∑ i ∈ S, M.violation t i μ := fun μ => by linarith [h μ]
  apply (M.sample_mono_law (g := fun μ => (B+ε/2) + C * ∑ i ∈ S, M.violation t i μ)
    hb (s n) m n).trans
  rw [M.average_penalty _ hm hn (M.violation t)]
  have hl := Finset.sum_le_card_nsmul S _ _ he
  rw [nsmul_eq_mul] at hl
  have heq : δ * (C*(S.card+1)) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hl hC.le,mul_pos hC hd]

end SBM
end Visibility
