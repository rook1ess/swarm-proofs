module
public import Visibility.SparseStars
public import Visibility.PotentialDeficit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin GraphKL Visibility.Star Astra.Binary Grow
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {t ε : ℝ}

theorem sparse_residual_limit (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (f : C(Msg L,ℝ)) (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, let m : ℕ := z.1; let n : ℕ := z.2;
      M.sampleEval (s n) m n (fun μ => (M.residual t f μ)^2) ≤ ε := by
  let A := (⟨_,M.residual_cont ht.le f⟩ : C(Law L,ℝ))
  let B := ‖A‖+1
  have hB : 0 < B := by unfold B; positivity
  have hb (μ) : |M.residual t f μ| ≤ B := (A.norm_coe_le_norm μ).trans (le_add_of_nonneg_right zero_le_one)
  let δ := ε/4/B
  have hd : 0 < δ := by unfold δ; positivity
  have he := uniform_density (F := fun u μ => M.bpValue u μ f) ht
    (fun R => M.bpValue_cont R f) (old_near hs) hd
  have hT := lt_trans ht (lt_add_one t)
  have h₁ := (hs.comp (tendsto_add_atTop_nat 1)).eventually (Ioo_mem_nhds ht (lt_add_one t))
  have h₂ := (old_near hs).eventually (Ioo_mem_nhds ht (lt_add_one t))
  apply budget_succ (P := fun m n => M.sampleEval (s n) m n (fun μ => (M.residual t f μ)^2) ≤ ε)
  filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),
    size_large.eventually (eventually_gt_atTop (0:ℕ)),size_large.eventually he,
    size_large.eventually h₁,size_large.eventually h₂,
    M.sparse_remove_limit hT (M.witnessTest ht.le f) (half_pos hε),
    M.sparse_root_limit hT f hd] with z hm hn hc hg hh hl hu
  rcases z with ⟨m,n⟩
  dsimp only at *
  have : NeZero n := ⟨hn.ne'⟩
  let r := oldDensity n (s (n+1))
  have hx := hl (s (n+1)) ⟨hg.1,hg.2.le⟩
  have hy := M.witness_bound (n := n) ht.le f hB hb r hm hc
    (hu r ⟨hh.1,hh.2.le⟩ (M.channel r))
  rw [← M.mean_residual_sq ht.le f (s (n+1)) hm 0]
  have hh' : B*(δ+δ) = ε/2 := by unfold δ; field_simp; ring
  rw [hh'] at hy
  exact (sub_le_iff_le_add.mp (abs_le.mp hx).2).trans ((add_le_add le_rfl hy).trans_eq (add_halves _))

theorem sparse_deviation_limit {t ε : ℝ} (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (i : Checks L) (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, let m : ℕ := z.1; let n : ℕ := z.2; M.sampleEval (s n) m n (M.deviation t i) ≤ ε := by
  cases i with
  | inl a =>
    filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),
      size_large.eventually (eventually_gt_atTop (0:ℕ)),
      size_large.eventually ((step_zero 2).eventually_lt_const hε)] with z hm hn he
    rcases z with ⟨m,n⟩
    dsimp only at *
    have : NeZero n := ⟨hn.ne'⟩
    exact (M.center_bound a (s n) hm).trans he.le
  | inr f => exact M.sparse_residual_limit ht hs f hε

theorem sparse_fixed_concentration (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    {f : Law L → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ μ, M.Fixed t μ → f μ ≤ B)
    (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, let m : ℕ := z.1; let n : ℕ := z.2; M.sampleEval (s n) m n f ≤ B + ε := by
  obtain ⟨S,C,hC,h⟩ := compact_tests (f := fun μ => f μ - B) (g := M.deviation t)
    (hf.sub continuous_const) (M.deviation_cont ht) (M.deviation_pos t)
    (fun μ h => sub_nonpos.mpr (hB μ (M.deviation_zero ht μ h))) (half_pos hε)
  let δ := ε/2/(C*(S.card+1))
  have hd : 0 < δ := by unfold δ; positivity
  have ha : ∀ᶠ z in sparseBudgets, ∀ i ∈ S,
      M.sampleEval (s z.2) z.1 z.2 (M.deviation t i) ≤ δ :=
    S.eventually_all.mpr fun i _ => M.sparse_deviation_limit ht hs i hd
  filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),
    size_large.eventually (eventually_gt_atTop (0:ℕ)),ha] with z hm hn he
  rcases z with ⟨m,n⟩
  dsimp only at *
  have hb : ∀ μ, f μ ≤ (B+ε/2) + C * ∑ i ∈ S, M.deviation t i μ := fun μ => by linarith [h μ]
  apply (M.sample_mono_law (g := fun μ => (B+ε/2) + C * ∑ i ∈ S, M.deviation t i μ)
    hb (s n) m n).trans
  rw [M.average_penalty _ hm hn (M.deviation t)]
  have hl := Finset.sum_le_card_nsmul S _ _ he
  rw [nsmul_eq_mul] at hl
  have heq : δ * (C*(S.card+1)) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hl hC.le,mul_pos hC hd]

omit [DecidableEq L] in
theorem sparse_slope_small {d b : ℝ} (ht : 0 < t) (hd : 0 < d) (hb : 1 ≤ b) (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, let m : ℕ := z.1; let n : ℕ := z.2; ∀ u, 0 < u → u ≤ t →
      Small (u/n) b ∧ slopeCost (L := L) d b u m n ≤ ε := by
  let a := width d b * b / 2
  have hm : Tendsto (fun m : ℕ => a * ((Fintype.card L:ℝ) / Real.sqrt m)) atTop (𝓝 0) := by
    simpa only [rootStep,mul_zero] using (step_zero (Fintype.card L:ℝ)).const_mul a
  have h₁ := tendsto_natCast_atTop_atTop.const_div_atTop ((2*b+1)^2/2)
  have h₂ := tendsto_natCast_atTop_atTop.const_div_atTop (t*edgeCost d b)
  filter_upwards [budget_large.eventually (hm.eventually_lt_const (by positivity : 0 < ε/3)),
    size_large.eventually (small_eventually ht hb),
    size_large.eventually (h₁.eventually_lt_const (by positivity : 0 < ε/3)),
    size_large.eventually (h₂.eventually_lt_const (by positivity : 0 < ε/3))] with z hm' hn ha hc
  rcases z with ⟨m,n⟩
  dsimp only at *
  intro u hu hut
  refine ⟨hn.2.reduce (div_pos hu hn.1) (div_le_div_of_nonneg_right hut hn.1.le),?_⟩
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hut hn.1.le)
    (cost_pos hd (zero_lt_one.trans_le hb)).le
  rw [div_mul_eq_mul_div t] at hh
  have hh' : (2*b+1)^2/(2*n) ≤ ε/3 := by rw [← div_div]; exact ha.le
  unfold slopeCost samplingCost
  unfold a at hm'
  linarith

theorem sparse_cavity_step (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, let m : ℕ := z.1; let n : ℕ := z.2; ∀ [NeZero n],
      let s := oldDensity n t
      M.pinCost t m (n+1) - M.pinCost t m n ≤ M.sampleEval s m n (M.potential s) + ε := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  have h₃ : 0 < ε/3 := by positivity
  filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),
    M.sparse_birth_kl_limit ht h₃,sparse_slope_small (L := L) ht hd hb (div_pos h₃ ht),
    (ratio_zero (Fintype.card L)).eventually_lt_const h₃] with z hm hn h hs
  rcases z with ⟨m,n⟩
  dsimp only at *
  intro inst
  let s := oldDensity n t
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs' := old_pos ht hn'
  obtain ⟨sm,hb'⟩ := h t ht le_rfl
  have hl := hn s ⟨hs',(old_lt ht n).le⟩ (M.channel s)
  apply (M.pin_increment ht hd sm hw hm hl).trans
  have ha : s*slopeCost (L := L) d b t m n ≤ ε/3 := by
    apply (mul_le_mul_of_nonneg_left hb' hs'.le).trans
    apply (mul_le_mul_of_nonneg_right (old_lt ht n).le (div_pos h₃ ht).le).trans_eq
    exact mul_div_cancel₀ _ ht.ne'
  unfold s at *
  linarith

theorem sparse_sum_penalty (ht : 0 < t) {g : Law L → ℝ} (hg : Continuous g)
    (hz : ∀ μ, M.Maximizes t μ → g μ ≤ 0) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in sparseBudgets, let m : ℕ := z.1; let n : ℕ := z.2;
      M.sampleEval (oldDensity n t) m n g + C * (M.pinnedCost t m (n+1) -
        M.pinnedCost t m n - M.F t) ≤ ε := by
  have h₄ : 0 < ε/4 := by positivity
  obtain ⟨C,hC,h⟩ := compact_penalty (M.fixed_compact ht.le).isClosed hg
    (continuous_const.sub (M.potential_cont ht.le))
    (fun μ hm => sub_nonneg.mpr (M.fixed_le ht.le hm))
    (fun μ hm he => hz μ ⟨hm,(sub_eq_zero.mp he).symm⟩) h₄
  let δ := ε/4/C
  have hd : 0 < δ := div_pos h₄ hC
  let G := fun μ => g μ - C*(M.F t - M.potential t μ)
  have hf := M.sparse_fixed_concentration ht (old_tendsto t) (f := G)
    (hg.sub (continuous_const.mul (continuous_const.sub (M.potential_cont ht.le))))
    (B := ε/4) (fun μ hm => sub_le_iff_le_add.mpr (h μ hm)) h₄
  have hu := uniform_density (F := M.potential) ht M.all_value_cont (old_tendsto t) hd
  refine ⟨C,hC,?_⟩
  filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),
    size_large.eventually (eventually_gt_atTop (0:ℕ)),hf,M.sparse_cavity_step ht hd,
    size_large.eventually hu] with z hm hn hx hy hh
  rcases z with ⟨m,n⟩
  dsimp only at *
  have inst : NeZero n := ⟨hn.ne'⟩
  have he' := @hy inst
  have hm' := M.sample_mono_law (f := fun μ => M.potential (oldDensity n t) μ - M.potential t μ)
    (g := fun _ => δ) (fun μ => (abs_le.mp (hh μ)).2) (oldDensity n t) m n
  rw [sample_sub,sample_const _ _ hm hn] at hm'
  unfold G at hx
  rw [sample_sub,sample_scale,sample_sub,sample_const _ _ hm hn] at hx
  rw [pinnedCost_eq,pinnedCost_eq]
  have heq : δ*C = ε/4 := div_mul_cancel₀ _ hC.ne'
  have hc := mul_le_mul_of_nonneg_left (add_le_add he' hm') hC.le
  linarith

end SBM
end Visibility
