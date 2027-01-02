module

public import Astra.OffCritical

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology
namespace Sym
variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t : ℝ}

/-- One finite scale and one positive increment suffice, together with an
    upper bound at the transition. -/
def WindowEstimate (t : ℝ) :=
  (∃ B, ∀ᶠ k : ℕ in atTop, Real.sqrt (k+1 : ℕ)*S.D (k+1) t ≤ B) ∧
  (∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    c ≤ Real.sqrt (k+1 : ℕ)*(S.D (k+1) (t + step (k+1) a) - S.D (k+1) t))

theorem energy_of_increment (ht : 0 < t)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hg : ∀ᶠ k : ℕ in atTop,
      c ≤ Real.sqrt (k+1 : ℕ)*(S.D (k+1) (t + step (k+1) a) - S.D (k+1) t)) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ k : ℕ in atTop, e ≤ S.E (k+1) (t+step (k+1) a) := by
  have hr := S.hr.1
  refine ⟨c/(4*a*S.r^2),by positivity,?_⟩
  filter_upwards [hg,S.regular_eventually (t+1),(tendsto_step a).eventually_le_const zero_lt_one,
    (tendsto_size.const_div_atTop (S.C₂ (t+1))).eventually_le_const
      (show 0 < c/(2*a) by positivity)] with k hk hn hs he
  have hn' := S.regular_down hn (add_le_add le_rfl hs)
  have hh := (S.finite_bounds ht (lt_add_of_pos_right t (step_pos (k+1) ha)) hn').2
  have hb := hk.trans (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
  rw [add_sub_cancel_left,← mul_assoc (Real.sqrt _) (step _ _),step_mul] at hb
  have hd : S.C₂ (t+step (k+1) a) ≤ S.C₂ (t+1) := by unfold C₂; gcongr
  have hu := (div_le_div_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (k+1))).trans he
  rw [le_div_iff₀ (by positivity : 0 < 2*a)] at hu
  rw [div_le_iff₀ (by positivity : 0 < 4*a*S.r^2)]
  linarith

theorem boundary_of_window (h : S.WindowEstimate S.threshold) : S.Boundary := by
  obtain ⟨⟨B,hB⟩,a,c,ha,hc,hg⟩ := h
  obtain ⟨e,he,he'⟩ := S.energy_of_increment S.threshold_pos ha hc hg
  obtain ⟨d,ρ,hd,hr,h⟩ := S.transfer_back S.threshold_pos ha he he'
  refine ⟨S.no_high_of_bound S.threshold_pos hB,
    S.mean_of_success hd hr (h.mono fun _ hk => hk _ ⟨hd,le_rfl⟩),d,hd,?_⟩
  intro δ hδ
  refine ⟨hr.trans_le ?_,S.gap_limsup S.threshold_pos hδ.1 hB⟩
  exact le_liminf_of_le (isBoundedUnder_of_eventually_le (Eventually.of_forall fun k =>
    (S.opt_unit (k+1) S.threshold δ).2)).isCoboundedUnder_ge (h.mono fun _ hk => hk _ hδ)

theorem window_of_rate (hq : 5 ≤ Fintype.card L) (h : S.RateAt S.threshold) :
    S.WindowEstimate S.threshold := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨c,hc,hg⟩ := S.critical_growth (S.strict_KS hq)
  obtain ⟨a,ha⟩ := exists_gt (max 0 ((2*B+1)/c))
  have hap := (le_max_left _ _).trans_lt ha
  have hhi := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt ha)
  refine ⟨⟨B,S.cap hB S.at_threshold⟩,a,1,hap,one_pos,?_⟩
  filter_upwards [hB,(tendsto_step a).eventually_le_const zero_lt_one] with k hk hs
  have hu : S.threshold + step (k+1) a ∈ Set.Icc S.threshold (S.threshold+1) :=
    ⟨le_add_of_nonneg_right (step_pos _ hap).le,add_le_add_right hs _⟩
  have hh := mul_le_mul_of_nonneg_left (hg _ hu) (Real.sqrt_nonneg ((k+1:ℕ):ℝ))
  rw [add_sub_cancel_left,mul_left_comm,step_mul] at hh
  have hlo := (abs_le.mp (hk _ hu)).1
  have hcap := (abs_le.mp (hk _ ⟨le_rfl,by linarith⟩)).2
  linarith

end Sym
end Astra
