module

public import Astra.BadMass

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Binary Filter Topology

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {n : ℕ} [NeZero n] {t c : ℝ}

def margin (t c : ℝ) := c/S.crossConst t
def failureConst (t c : ℝ) := 1/c + S.varianceConst t / c^2

omit [DecidableEq L] in
theorem margin_pos (ht : 0 < t) (hc : 0 < c) : 0 < S.margin t c :=
  div_pos hc (S.cross_pos ht)

theorem exponential_bound {x : ℝ} (hx : 0 < x) :
    Real.exp (-(2*x)) * Real.exp x ≤ 1/x := by
  rw [← Real.exp_add, show -(2*x)+x = -x by ring, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

/-- Finite-size, deterministic, graph-only recovery. The proof controls the
    posterior mass of all poorly matched candidates in a single estimate. -/
theorem strong_finite (ht : 0 < t) (s : Small (t/n) S.upper)
    (hc : 0 < c) (hD : 3*c ≤ S.D n t) :
    1 - S.opt n t (S.margin t c) ≤ S.failureConst t c / n := by
  let δ := S.margin t c
  let p := S.model.joint n t
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he := p.expect_mono fun z => S.bad_pointwise s hc hD δ z.1 z.2
  rw [expect_add, expect_mul_left, expect_div] at he
  have hb := S.rawBad_bound ht s δ
  rw [show S.crossConst t * δ = c from mul_div_cancel₀ _ (S.cross_pos ht).ne'] at hb
  have hv := S.logZ_variance s
  apply ((S.bad_dominates t δ).trans he).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
      (div_le_div_of_nonneg_right hv (sq_nonneg _))).trans
  rw [mul_assoc 2]
  apply (add_le_add (exponential_bound (mul_pos hn hc)) le_rfl).trans_eq
  unfold failureConst
  field_simp

theorem high_of_extensive (ht : 0 < t) (hc : 0 < c)
    (hD : ∀ᶠ k : ℕ in atTop, 3*c ≤ S.D (k+1) t) : S.High t := by
  let δ := S.margin t c
  refine ⟨δ, S.margin_pos ht hc, fun k => S.best (k+1) t δ,?_⟩
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    (tendsto_size.const_div_atTop (S.failureConst t c))
  rw [sub_zero] at hlim
  apply hlim.squeeze' tendsto_const_nhds
  · filter_upwards [hD,S.regular_eventually t] with k hk hn
    exact (sub_le_comm.mp (S.strong_finite ht (S.small ht hn) hc hk))
  · exact Eventually.of_forall fun k => (S.opt_unit (k+1) t δ).2

theorem high_of_positive {d : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hD : Tendsto (fun k : ℕ => S.D (k+1) t) atTop (𝓝 d)) : S.High t :=
  S.high_of_extensive ht (show 0 < d/4 by positivity)
    (hD.eventually_const_le (by linarith))

theorem high_mean (hh : S.High t) : S.Mean t := by
  obtain ⟨δ,hδ,f,hf⟩ := hh
  apply S.mean_of_success hδ (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hf.eventually_const_le (show (1:ℝ)/2 < 1 by norm_num)] with k hk
  exact hk.trans (S.prob_le _ _ _)

theorem approx_tendsto {F : ℝ → ℝ} {B : ℝ} (h : S.Approx F t B) :
    Tendsto (fun k : ℕ => S.D (k+1) t) atTop (𝓝 (F t)) := by
  have hh := (Real.tendsto_sqrt_atTop.comp tendsto_size).const_div_atTop B
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hh.eventually_lt_const hε] with k hk hlt
  have hn : 0 < Real.sqrt ((k+1 : ℕ) : ℝ) := by positivity
  have he := hk t ⟨le_rfl, by linarith⟩
  rw [abs_mul, abs_of_pos hn] at he
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((le_div_iff₀ hn).mpr (by rw [mul_comm]; exact he)) hlt

/-- Recovery criterion for any local square-root approximation of the actual KL. -/
theorem high_iff_of_approx {F : ℝ → ℝ} {B : ℝ} (ht : 0 < t) (h : S.Approx F t B) :
    S.High t ↔ 0 < F t := by
  refine ⟨fun hh => ?_,fun hp => S.high_of_positive ht hp (S.approx_tendsto h)⟩
  have hn : 0 ≤ F t := ge_of_tendsto (S.approx_tendsto h)
    ((S.regular_eventually t).mono fun _ hk => S.D_nonneg ht hk)
  exact hn.lt_of_ne fun he => S.no_high_of_bound ht (S.cap h he.symm) hh

end Astra.Sym
