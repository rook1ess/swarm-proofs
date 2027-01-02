module

public import Astra.Recovery

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)

def step (n : ℕ) (a : ℝ) := a / Real.sqrt n

theorem step_pos (n : ℕ) [NeZero n] {a : ℝ} (ha : 0 < a) : 0 < step n a := by
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact div_pos ha (Real.sqrt_pos.mpr hp)

theorem step_mul (n : ℕ) [NeZero n] (a : ℝ) : Real.sqrt n * step n a = a := by
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne'

theorem step_sq (n : ℕ) [NeZero n] (a : ℝ) : (n : ℝ) * step n a ^ 2 = a^2 := by
  rw [← Real.sq_sqrt (Nat.cast_nonneg n), ← mul_pow, step_mul]

theorem tendsto_size : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

theorem tendsto_step (a : ℝ) : Tendsto (fun k => step (k+1) a) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_size).const_div_atTop a

omit [DecidableEq L] [Nontrivial L] in
theorem regular_eventually (t : ℝ) : ∀ᶠ k : ℕ in atTop, S.regular (k+1) t :=
  tendsto_size.eventually (eventually_ge_atTop (2*t*S.upper))

omit [DecidableEq L] in
theorem regular_down {n : ℕ} {s t : ℝ} (ht : S.regular n t) (hle : s ≤ t) :
    S.regular n s := by
  have hh : 0 ≤ S.upper := by linarith [S.upper_ge]
  unfold regular at *
  exact le_trans (by gcongr) ht

omit [DecidableEq L] in
theorem C₀_pos : 0 < S.C₀ := by unfold C₀; linarith [S.upper_ge]

variable {n : ℕ} [NeZero n] {t δ a B : ℝ}

theorem left_step (ha : 0 < a) (hst : step n a < t)
    (hn : S.regular n t) (hB : Real.sqrt n * S.D n t ≤ B) :
    a*(S.r^2*S.E n (t-step n a)) ≤ S.C₀*B + a*(S.C₁ t/n) := by
  have hu := sub_pos.mpr hst
  have hlt := sub_lt_self t (step_pos n ha)
  have he := (S.finite_bounds hu hlt hn).1
  rw [sub_sub_cancel] at he
  have hD := S.D_nonneg hu (S.regular_down hn hlt.le)
  have h := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (n : ℝ))
  rw [mul_add, ← mul_assoc, step_mul, ← mul_assoc (Real.sqrt _) (step n a), step_mul] at h
  apply h.trans
  apply add_le_add _ le_rfl
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ S.C₀_pos.le
  linarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hD]

/-- Uniform over all estimators and all large sizes, even along subsequences
    where only the stated KL budget is known. -/
theorem exclusion (ht : 0 < t) (hδ : 0 < δ) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop,
      Real.sqrt (k+1 : ℕ) * S.D (k+1) t ≤ B → S.opt (k+1) t δ ≤ 1-ε := by
  let c := S.r^2 * required L δ / 2
  have hc : 0 < c := div_pos (mul_pos (pow_pos S.hr.1 2) (required_pos hδ)) (by norm_num)
  obtain ⟨a,ha⟩ := exists_gt (max 0 (S.C₀*B/c))
  have hap := (le_max_left _ _).trans_lt ha
  let b := Real.exp (2*a^2*S.upper/t)
  have hb : 0 < b := Real.exp_pos _
  refine ⟨1/(4*b), by positivity, ?_⟩
  filter_upwards [S.regular_eventually t, (tendsto_step a).eventually_lt_const ht,
    (tendsto_size.const_div_atTop (S.C₁ t)).eventually_le_const hc] with k hn hst herr
  intro hB
  have hs := step_pos (k+1) hap
  have hu := sub_pos.mpr hst
  have he := S.left_step hap hst hn hB
  have hlo : S.opt (k+1) (t-step (k+1) a) δ < 1/2 := by
    by_contra! h
    have hf := S.half_implies hδ h
    have h1 : S.C₀*B < a*c := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt ha)
    have h2 := mul_le_mul_of_nonneg_left herr hap.le
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (sq_nonneg S.r)) hap.le
    unfold c at h1 h2
    linarith
  have hsq : ((k+1 : ℕ) : ℝ) * (t-step (k+1) a - t)^2 ≤ a^2 := by
    rw [sub_right_comm, sub_self, zero_sub, neg_sq, step_sq]
  have htr := (S.control_opt ht hu hn (S.regular_down hn (sub_le_self _ hs.le)) hsq δ).2
  change _ ≤ b * _ at htr
  have hh : 1/4 ≤ b*(1-S.opt (k+1) t δ) := by
    exact le_trans (by nlinarith [sq_nonneg (S.opt (k+1) (t-step (k+1) a) δ - 1/2)]) htr
  rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < 4*b)]
  linarith

def High (t : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ f : (k : ℕ) → Estimator (k+1) L,
    Tendsto (fun k => S.prob t δ (f k)) atTop (𝓝 1)

def Mean (t : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ f : (k : ℕ) → Estimator (k+1) L,
    ∀ᶠ k in atTop, 1/qreal L + δ ≤ S.expected t (f k)

/-- No variational principle or error-rate hypothesis is used in this necessity. -/
theorem high_forces_growth (ht : 0 < t) (hh : S.High t) :
    Tendsto (fun k : ℕ => Real.sqrt (k+1 : ℕ)*S.D (k+1) t) atTop atTop := by
  obtain ⟨δ,hδ,f,hf⟩ := hh
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨ε,hε,he⟩ := S.exclusion ht hδ B
  filter_upwards [he, hf.eventually_const_lt (sub_lt_self 1 hε)] with k hk hw
  exact le_of_not_ge fun hB => (hw.trans_le (S.prob_le t δ (f k))).not_ge (hk hB)

theorem no_high_of_bound (ht : 0 < t)
    (hb : ∀ᶠ k : ℕ in atTop, Real.sqrt (k+1 : ℕ)*S.D (k+1) t ≤ B) :
    ¬ S.High t := by
  intro hh
  obtain ⟨_,hu,hl⟩ := (hb.and ((S.high_forces_growth ht hh).eventually (eventually_gt_atTop B))).exists
  exact hl.not_ge hu

end Astra.Sym
