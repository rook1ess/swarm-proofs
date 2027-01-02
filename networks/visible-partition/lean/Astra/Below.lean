module

public import Astra.Critical

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {t u : ℝ}

theorem energy_vanish (ht : 0 < t) (hu : t < u)
    (hD : Tendsto (fun k : ℕ => S.D (k+1) u) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => S.E (k+1) t) atTop (𝓝 0) := by
  have hr := S.hr.1
  have hh := sub_pos.mpr hu
  have hp : 0 < (u-t)*S.r^2 := by positivity
  have he := ((hD.const_mul S.C₀).add
    ((tendsto_size.const_div_atTop (S.C₁ u)).const_mul (u-t))).div_const ((u-t)*S.r^2)
  simp only [mul_zero, add_zero, zero_div] at he
  apply tendsto_const_nhds.squeeze' he
  · exact Eventually.of_forall fun k => FiniteLaw.expect_nonneg _ fun _ => energy_nonneg _ _
  filter_upwards [S.regular_eventually u] with k hn
  rw [le_div_iff₀ hp]
  have hd := S.D_nonneg ht (S.regular_down hn hu.le)
  have h := (S.finite_bounds ht hu hn).1
  linarith [mul_nonneg S.C₀_pos.le hd]

theorem gain_vanish
    (hE : Tendsto (fun k : ℕ => S.E (k+1) t) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => S.G (k+1) t) atTop (𝓝 0) := by
  have h := hE.const_mul (lossFactor L)
  rw [mul_zero] at h
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun k => hb.trans_le
      (FiniteLaw.expect_nonneg _ fun _ => FiniteLaw.expect_nonneg _ fun _ => gain_nonneg _ _ _)
  · intro b hb
    filter_upwards [h.eventually_lt_const (pow_pos hb 4)] with k hk
    exact lt_of_not_ge fun hle => hk.not_ge
      ((pow_le_pow_left₀ hb.le hle 4).trans (S.gain_energy _ _).2)

theorem opt_vanish {δ : ℝ} (hδ : 0 < δ)
    (hG : Tendsto (fun k : ℕ => S.G (k+1) t) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => S.opt (k+1) t δ) atTop (𝓝 0) := by
  have hh := hG.div_const (qreal L*δ)
  rw [zero_div] at hh
  apply tendsto_const_nhds.squeeze hh
  · exact fun k => (S.opt_unit (k+1) t δ).1
  · intro k
    rw [le_div_iff₀ (mul_pos (qpos L) hδ), mul_comm]
    exact (S.win_energy _ _ hδ.le).1

theorem expected_vanish (f : (k : ℕ) → Estimator (k+1) L)
    (hG : Tendsto (fun k : ℕ => S.G (k+1) t) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => S.expected t (f k)) atTop (𝓝 (1/qreal L)) := by
  have hh := (hG.add_const 1).div_const (qreal L)
  rw [zero_add] at hh
  apply tendsto_const_nhds.squeeze hh
  · exact fun k => (S.expected_bounds t (f k)).1
  · intro k
    rw [le_div_iff₀ (qpos L)]
    nlinarith [(S.expected_bounds t (f k)).2]

/-- For every estimator, including a sequence chosen with knowledge of the model,
    the expected accuracy and the probability of each positive deviation converge. -/
def Trivial (t : ℝ) : Prop :=
  ∀ f : (k : ℕ) → Estimator (k+1) L,
    Tendsto (fun k => S.expected t (f k)) atTop (𝓝 (1/qreal L)) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun k => S.prob t δ (f k)) atTop (𝓝 0)

theorem below (ht : 0 < t) (hu : t < u)
    (hD : Tendsto (fun k : ℕ => S.D (k+1) u) atTop (𝓝 0)) :
    S.Trivial t ∧ ¬ S.High t ∧ ¬ S.Mean t := by
  have hg := S.gain_vanish (S.energy_vanish ht hu hD)
  have hall : S.Trivial t := by
    intro f
    refine ⟨S.expected_vanish f hg,?_⟩
    intro δ hδ
    exact tendsto_const_nhds.squeeze (S.opt_vanish hδ hg)
      (fun k => (S.prob_unit t δ (f k)).1) (fun k => S.prob_le t δ (f k))
  refine ⟨hall,?_,?_⟩
  · rintro ⟨δ,hδ,f,h⟩
    exact zero_ne_one (tendsto_nhds_unique ((hall f).2 δ hδ) h)
  · rintro ⟨δ,hδ,f,h⟩
    obtain ⟨_,h₁,h₂⟩ := (h.and ((hall f).1.eventually_lt_const
      (lt_add_of_pos_right (1/qreal L) hδ))).exists
    exact h₂.not_ge h₁

end Astra.Sym
