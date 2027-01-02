module

public import Astra.Window

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {t a c e B : ℝ} {F : ℝ → ℝ}

def Approx (F : ℝ → ℝ) (t B : ℝ) :=
  ∀ᶠ k : ℕ in atTop, ∀ u ∈ Set.Icc t (t+1),
    |Real.sqrt (k+1 : ℕ) * (S.D (k+1) u - F u)| ≤ B

def RightGrowth (F : ℝ → ℝ) (t c : ℝ) :=
  ∀ u ∈ Set.Icc t (t+1), c*(u-t) ≤ F u - F t

theorem cap (h : S.Approx F t B) (hz : F t = 0) :
    ∀ᶠ k : ℕ in atTop, Real.sqrt (k+1 : ℕ) * S.D (k+1) t ≤ B := by
  filter_upwards [h] with k hk
  simpa only [hz, sub_zero] using (abs_le.mp (hk t ⟨le_rfl, by linarith⟩)).2

theorem right_step {n : ℕ} [NeZero n] (ht : 0 < t) (ha : 0 < a)
    (hn : S.regular n (t+step n a)) (hs : step n a ≤ 1)
    (hd : ∀ u ∈ Set.Icc t (t+1), |Real.sqrt n * (S.D n u - F u)| ≤ B)
    (hg : RightGrowth F t c) :
    c*a-2*B ≤ a*(2*S.r^2*S.E n (t+step n a) + S.C₂ (t+1)/n) := by
  have hp := step_pos n ha
  have hu : t+step n a ∈ Set.Icc t (t+1) := ⟨by linarith, by linarith⟩
  have hh := Real.sqrt_nonneg (n : ℝ)
  have he := (S.finite_bounds ht (lt_add_of_pos_right t hp) hn).2
  rw [add_sub_cancel_left] at he
  have hb := mul_le_mul_of_nonneg_left he hh
  rw [← mul_assoc (Real.sqrt _) (step n a), step_mul] at hb
  have hi := mul_le_mul_of_nonneg_left (hg _ hu) hh
  rw [add_sub_cancel_left, mul_left_comm (Real.sqrt _) c, step_mul] at hi
  have hd₁ := (abs_le.mp (hd t ⟨le_rfl, by linarith⟩)).2
  have hd₂ := (abs_le.mp (hd _ hu)).1
  have h0 : c*a-2*B ≤ Real.sqrt n*(S.D n (t+step n a)-S.D n t) := by linarith
  apply (h0.trans hb).trans
  unfold C₂
  gcongr

theorem shifted_energy (ht : 0 < t) (hc : 0 < c)
    (hd : S.Approx F t B) (hg : RightGrowth F t c) :
    ∃ a e : ℝ, 0 < a ∧ 0 < e ∧ ∀ᶠ k : ℕ in atTop, e ≤ S.E (k+1) (t+step (k+1) a) := by
  obtain ⟨a,ha⟩ := exists_gt (max 0 (4*B/c))
  have hap := (le_max_left _ _).trans_lt ha
  have hB := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt ha)
  have hr := S.hr.1
  refine ⟨a,c/(8*S.r^2),hap,by positivity,?_⟩
  filter_upwards [hd, S.regular_eventually (t+1), (tendsto_step a).eventually_le_const zero_lt_one,
    (tendsto_size.const_div_atTop (S.C₂ (t+1))).eventually_le_const
      (show 0 < c/4 by positivity)] with k hk hn hs he
  have hn' := S.regular_down hn (add_le_add le_rfl hs)
  have h := S.right_step ht hap hn' hs hk hg
  rw [div_le_iff₀ (by positivity : 0 < 8*S.r^2)]
  apply le_of_mul_le_mul_left _ hap
  linarith [mul_le_mul_of_nonneg_left he hap.le]

theorem transfer_back (ht : 0 < t) (ha : 0 < a) (he : 0 < e)
    (hh : ∀ᶠ k : ℕ in atTop, e ≤ S.E (k+1) (t+step (k+1) a)) :
    ∃ δ₀ ρ : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ ∀ᶠ k : ℕ in atTop,
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀, ρ ≤ S.opt (k+1) t δ := by
  let d := e/(2*(qreal L-1)*qreal L)
  have hd : 0 < d := by
    have := qlarge L
    have := qpos L
    unfold d
    positivity
  let b := Real.exp (2*a^2*S.upper/t)
  have hb : 0 < b := Real.exp_pos _
  refine ⟨d,d^2/b,hd,by positivity,?_⟩
  filter_upwards [hh, S.regular_eventually (t+1),
    (tendsto_step a).eventually_le_const zero_lt_one] with k hk hn hs
  intro δ hδ
  have hp := step_pos (k+1) ha
  have hn' := S.regular_down hn (add_le_add le_rfl hs)
  have hn₀ := S.regular_down hn (show t ≤ t+1 by linarith)
  have hs' : ((k+1 : ℕ) : ℝ) * (t+step (k+1) a - t)^2 ≤ a^2 := by
    rw [add_sub_cancel_left, step_sq]
  have hr := (S.control_opt ht (add_pos ht hp) hn₀ hn' hs' δ).1
  rw [div_le_iff₀ hb, mul_comm _ b]
  exact (pow_le_pow_left₀ hd.le (S.prob_of_energy hk hδ.1.le hδ.2) 2).trans hr

theorem mean_of_success {d ρ : ℝ} (hd : 0 < d) (hr : 0 < ρ)
    (h : ∀ᶠ k : ℕ in atTop, ρ ≤ S.opt (k+1) t d) : S.Mean t := by
  refine ⟨d*ρ,mul_pos hd hr,fun k => S.maximize (k+1) t,?_⟩
  filter_upwards [h] with k hk
  have hh := (mul_le_mul_of_nonneg_left hk (mul_pos (qpos L) hd).le).trans
    (S.win_energy _ t hd.le).1
  rw [← S.expected_max] at hh
  apply le_of_mul_le_mul_left _ (qpos L)
  rw [mul_add, mul_div_cancel₀ _ (qpos L).ne']
  linarith

theorem positive_side (ht : 0 < t) (hc : 0 < c)
    (hd : S.Approx F t B) (hg : RightGrowth F t c) :
    S.Mean t ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀,
      0 < liminf (fun k : ℕ => S.opt (k+1) t δ) atTop := by
  obtain ⟨a,e,ha,he,hs⟩ := S.shifted_energy ht hc hd hg
  obtain ⟨d,ρ,hd',hr,h⟩ := S.transfer_back ht ha he hs
  refine ⟨S.mean_of_success hd' hr (h.mono fun _ hk => hk _ ⟨hd',le_rfl⟩),d,hd',?_⟩
  intro δ hδ
  apply hr.trans_le
  apply le_liminf_of_le
  · exact (isBoundedUnder_of_eventually_le (Eventually.of_forall fun k =>
      (S.opt_unit (k+1) t δ).2)).isCoboundedUnder_ge
  · exact h.mono fun _ hk => hk δ hδ

theorem gap_limsup (ht : 0 < t) (hδ : 0 < a)
    (hb : ∀ᶠ k : ℕ in atTop, Real.sqrt (k+1 : ℕ)*S.D (k+1) t ≤ B) :
    limsup (fun k : ℕ => S.opt (k+1) t a) atTop < 1 := by
  obtain ⟨ε,hε,h⟩ := S.exclusion ht hδ B
  apply lt_of_le_of_lt _ (sub_lt_self _ hε)
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun k => (S.opt_unit (k+1) t a).1))
    (hb.mp h)

/-- Critical probability and expectation conclusions from a *local* KL approximation.
    This theorem lives below the variational-limit proof in the dependency graph. -/
theorem critical_of_rate (ht : 0 < t) (hc : 0 < c) (hz : F t = 0)
    (hd : S.Approx F t B) (hg : RightGrowth F t c) :
    ¬ S.High t ∧ S.Mean t ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀,
      0 < liminf (fun k : ℕ => S.opt (k+1) t δ) atTop ∧
      limsup (fun k : ℕ => S.opt (k+1) t δ) atTop < 1 := by
  obtain ⟨hm,d,hd',hl⟩ := S.positive_side ht hc hd hg
  have hb := S.cap hd hz
  exact ⟨S.no_high_of_bound ht hb,hm,d,hd',fun δ hδ => ⟨hl δ hδ,S.gap_limsup ht hδ.1 hb⟩⟩

end Astra.Sym
