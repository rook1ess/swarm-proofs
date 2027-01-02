module
public import BlockModel.Belief
public import Astra.DensityFinal

/-!
# The theorems of the statement

Each theorem has the same name and type as in `BlockModel/Challenge.lean`. The proofs are the
theorems of `Astra/`, moved from the density `d` to the density `d * n / (n - 1)`.
-/

@[expose] public section
noncomputable section
namespace BlockModel
open Finset Filter Topology MeasureTheory
open scoped Classical Nat
open Astra (FiniteLaw Controls Sym)
open VisiblePartition

variable {q : ℕ} {lam d : ℝ}

theorem two_labels (hq : 2 ≤ q) : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq

theorem threshold_bounds (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) :
    1 / lam ≤ threshold q lam ∧ threshold q lam < 1 / lam ^ 2 := by
  have := two_labels (by omega : 2 ≤ q)
  rw [threshold_eq h₀ h₁ hq, one_div, one_div]
  exact (sym q h₀ h₁).threshold_bounds (by rwa [Fintype.card_fin])

theorem threshold_iff (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) (hd : 0 < d) :
    threshold q lam ≤ d ↔
      ∃ μ, IsFixed q lam d μ ∧ Informative μ ∧ 0 ≤ potential q lam d μ := by
  have := two_labels (by omega : 2 ≤ q)
  rw [threshold_eq h₀ h₁ hq]
  exact (solution_iff h₀ h₁ hq hd).symm

theorem recovery_above (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) (hd : threshold q lam < d) :
    ∃ η > 0, ∃ T : ∀ n, Estimator q n,
      Tendsto (fun n => success q n lam d η (T n)) atTop (𝓝 1) := by
  have := two_labels (by omega : 2 ≤ q)
  rw [threshold_eq h₀ h₁ hq] at hd
  let S := sym q h₀ h₁
  have hd₀ : 0 < d := S.threshold_pos.trans hd
  obtain ⟨δ, hδ, f, hf⟩ := ((S.recovery (by rwa [Fintype.card_fin]) d hd₀).2.1).mpr hd
  obtain ⟨C, _, hc⟩ := near_controls S.model hd₀
  have hc' := (tendsto_add_atTop_nat 1).eventually hc
  have h := mean_transfer (P := fun k => S.model.joint (k + 1) d)
    (Q := fun k => S.model.joint (k + 1) (shift (k + 1) d))
    (X := fun k z => 1 - Astra.win (FiniteLaw.uniform (Fin (k + 1))) δ z.1 (f k z.2)) one_pos
    (fun k z => ⟨sub_nonneg.mpr (win_unit _ _ _ _).2, sub_le_self _ (win_unit _ _ _ _).1⟩)
    (hc'.mono fun _ h => h.1) (by
      simp only [lose_eq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hf)
  simp only [lose_eq] at h
  have h' : Tendsto (fun k => S.prob (shift (k + 1) d) δ (f k)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine ⟨δ, hδ, fun n => match n with
    | 0 => fun _ i => i.elim0
    | k + 1 => toEst (f k), (tendsto_add_atTop_iff_nat 1).mp (h'.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [success_eq h₀ h₁ (by omega) hd₀.le, of_toEst]

theorem no_recovery_below (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) (hd : 0 < d)
    (hd' : d < threshold q lam) (T : ∀ n, Estimator q n) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => success q n lam d η (T n)) atTop (𝓝 0) := by
  have := two_labels (by omega : 2 ≤ q)
  rw [threshold_eq h₀ h₁ hq] at hd'
  let S := sym q h₀ h₁
  have hf := (((S.recovery (by rwa [Fintype.card_fin]) d hd).2.2.2.2.1 hd')
    fun k => ofEst (T (k + 1))).2 η hη
  obtain ⟨C, _, hc⟩ := near_controls S.model hd
  have hc' := (tendsto_add_atTop_nat 1).eventually hc
  have h := mean_transfer (P := fun k => S.model.joint (k + 1) d)
    (Q := fun k => S.model.joint (k + 1) (shift (k + 1) d))
    (X := fun k z => Astra.win (FiniteLaw.uniform (Fin (k + 1))) η z.1 (ofEst (T (k + 1)) z.2))
    one_pos (fun k z => win_unit _ _ _ _) (hc'.mono fun _ h => h.1)
    (by simpa only [S.prob_eq] using hf)
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [success_eq h₀ h₁ (by omega) hd.le, S.prob_eq]

theorem at_threshold (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) :
    ∀ᶠ η in 𝓝[>] 0, 0 < liminf (best q lam (threshold q lam) η) atTop ∧
      limsup (best q lam (threshold q lam) η) atTop < 1 := by
  have := two_labels (by omega : 2 ≤ q)
  rw [threshold_eq h₀ h₁ hq]
  let S := sym q h₀ h₁
  have ht := S.threshold_pos
  obtain ⟨_, _, a, ha, h⟩ := (S.recovery (by rwa [Fintype.card_fin]) _ ht).2.2.2.2.2.1 rfl
  obtain ⟨C, hC, hc⟩ := near_controls S.model ht
  filter_upwards [Ioc_mem_nhdsGT ha] with η hη
  obtain ⟨k₁, k₂⟩ := h η hη
  have hc' := (tendsto_add_atTop_nat 1).eventually hc
  have g := gap_transfer hC (u := fun k => S.opt (k + 1) S.threshold η)
    (v := fun k => S.opt (k + 1) (shift (k + 1) S.threshold) η)
    (fun k => S.opt_unit _ _ _) (fun k => S.opt_unit _ _ _)
    (hc'.mono fun k h => opt_controls S hC h.2 η) k₁ k₂
  have e : (fun k => best q lam S.threshold η (k + 1)) =ᶠ[atTop]
      fun k => S.opt (k + 1) (shift (k + 1) S.threshold) η := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact best_eq h₀ h₁ (by omega) ht.le η
  rw [← liminf_congr e, ← limsup_congr e] at g
  rwa [liminf_nat_add (best q lam S.threshold η) 1,
    limsup_nat_add (best q lam S.threshold η) 1] at g

theorem divergence_rate (hq : 2 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) :
    (∀ D, ∃ C, ∀ᶠ n : ℕ in atTop, ∀ d, 0 < d → d ≤ D →
      |divergence q n lam d - F q lam d| ≤ C / √n) ∧
    ∀ d, 0 < d → IsGreatest {x | ∃ μ, IsFixed q lam d μ ∧ potential q lam d μ = x} (F q lam d) := by
  have := two_labels hq
  let S := sym q h₀ h₁
  constructor
  · intro D
    rcases le_or_gt D 0 with hD | hD
    · exact ⟨0, Eventually.of_forall fun n d hd hd' => absurd (hd.trans_le hd') (not_lt.mpr hD)⟩
    obtain ⟨B, hB, h⟩ := S.uniform_kl (2 * D) (by linarith)
    refine ⟨B + 2 * D * S.slopeBound, ?_⟩
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually h, eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (D + 1))] with n hn h₂ h₃ d hd hd'
    have hp : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith [size_pos h₂])
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hn
    have hs := shift_ge h₂ hd.le
    have e₁ := hn (shift n d) ⟨hd.le.trans hs, (shift_le h₂ hd.le).trans (by linarith)⟩
    rw [abs_mul, abs_of_pos hp, ← le_div_iff₀' hp] at e₁
    have e₂ := S.F_increment hd.le hs
    have e₃ := S.F_mono hd.le hs
    have e₄ : S.F (shift n d) - S.F d ≤ 2 * D * S.slopeBound / √n := by
      have k := (shift_step h₂ hd.le).trans (div_le_div_of_nonneg_right
        (by linarith : 2 * d ≤ 2 * D) hp.le)
      exact (e₂.trans (mul_le_mul_of_nonneg_right k S.slopeBound_pos.le)).trans_eq (by ring)
    rw [divergence_eq h₀ h₁ h₂ hd (by linarith), F_eq h₀ h₁ hd.le, add_div]
    calc |S.D n (shift n d) - S.F d|
        = |(S.D n (shift n d) - S.F (shift n d)) + (S.F (shift n d) - S.F d)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add e₁ (by rw [abs_of_nonneg (sub_nonneg.mpr e₃)]; exact e₄)
  · intro d hd
    rw [F_eq h₀ h₁ hd.le]
    constructor
    · obtain ⟨μ, hf, he⟩ := S.attained hd.le
      exact ⟨μ.toMeasure, (fixed_iff h₀ h₁ hd.le _).mpr ⟨μ.2, hf⟩,
        (potential_eq h₀ h₁ μ.2).trans he⟩
    · rintro _ ⟨μ, hμ, rfl⟩
      obtain ⟨h, hf⟩ := (fixed_iff h₀ h₁ hd.le μ).mp hμ
      exact (potential_eq h₀ h₁ h).le.trans (S.fixed_le hd.le hf)

theorem divergence_pos (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) (hd : 0 < d) :
    0 < F q lam d ↔ threshold q lam < d := by
  have := two_labels (by omega : 2 ≤ q)
  rw [F_eq h₀ h₁ hd.le, threshold_eq h₀ h₁ hq]
  exact (sym q h₀ h₁).positive_iff hd

theorem weak_signal (hq : 5 ≤ q) :
    ∃ τ, 0 < τ ∧ τ < 1 ∧ Tendsto (fun lam => lam ^ 2 * threshold q lam) (𝓝[>] 0) (𝓝 τ) := by
  have := two_labels (by omega : 2 ≤ q)
  have hq' : 5 ≤ Fintype.card (Fin q) := by rwa [Fintype.card_fin]
  let X : ℝ → Sym (Fin q) := fun x =>
    if h : 0 < x ∧ x < 1 then ⟨x, h.1, h.2⟩ else ⟨1 / 2, by norm_num, by norm_num⟩
  have hX {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) : X x = sym q h₀ h₁ := dite_eq_left ⟨h₀, h₁⟩
  have near : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx using hx
  have hr : Tendsto (fun x => (X x).r) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [near] with x hx
    rw [hX hx.1 hx.2]
    rfl
  refine ⟨Astra.Sym.denseConstant (Fin q), Astra.Sym.dense_constant_pos,
    Astra.Sym.dense_constant_lt hq', (Astra.Sym.normalized_limit hq' hr).congr' ?_⟩
  filter_upwards [near] with x hx
  rw [hX hx.1 hx.2, threshold_eq hx.1 hx.2 hq]
  exact mul_comm _ _

end BlockModel
