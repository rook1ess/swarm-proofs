module

public import Astra.NoiseScale

@[expose] public section
noncomputable section
namespace Astra
universe u
open Filter Topology Binary

theorem small_factor {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ r*B < δ := by
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (show (0:ℝ)<1/2 by norm_num)
    (div_pos hδ (show 0 < |B|+1 by positivity)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr'
  exact ⟨r,hr,h₁.le, (mul_le_mul_of_nonneg_left (show B ≤ |B|+1 by linarith [le_abs_self B])
    hr.le).trans_lt ((lt_div_iff₀ (by positivity)).mp h₂)⟩

theorem count_scale {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ρ*n ≤ k ∧ (k:ℝ) ≤ 2*ρ*n := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop (1/ρ))] with n h
  have he : 1 ≤ ρ*n := by rw [mul_comm]; exact (div_le_iff₀ hr).mp h
  let k := ⌈ρ*n⌉₊
  have hlo : ρ*n ≤ k := Nat.le_ceil _
  have hhi : (k:ℝ) < ρ*n+1 := Nat.ceil_lt_add_one (by positivity)
  have hk : (0:ℝ) < k := by linarith
  have hu : (k:ℝ) ≤ 2*ρ*n := by linarith
  have hv : (k:ℝ) ≤ n := by nlinarith [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) n)]
  exact ⟨k,by exact_mod_cast hk,by exact_mod_cast hv,hlo,hu⟩

namespace Sym
variable {L : Type*} [Fintype L] [Nontrivial L] (S : Sym L)
  {σ δ : ℝ}

omit [Nontrivial L] in
theorem envelope_limit (V D T c ε ρ : ℝ) (hs : 0 < σ) (J : ℕ) :
    Tendsto (S.smoothEnvelope V D T c ε ρ σ J) atTop
      (𝓝 (J/(2*c)*(2*(2*ρ/σ*(4*S.upper^2))) + 2*c*S.upper^2 + ε)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := hn.const_div_atTop (T*fee S.lower S.upper + 2*S.upper^2)
  have h₂ := (((hn.const_mul_atTop hs).const_div_atTop (4*S.upper^2)).const_mul S.corrCost).sqrt
  have h₃ := (Real.tendsto_sqrt_atTop.comp hn).const_div_atTop
    (S.varScale (V+T*S.upper*S.width^2) (D+S.graphShift T)/ρ)
  have hh := (h₁.add h₂).add ((((h₃.add_const (2*(2*ρ/σ*(4*S.upper^2)))).const_mul
    ((J:ℝ)/(2*c))).add_const (2*c*S.upper^2)).add_const ε)
  simpa only [mul_zero,Real.sqrt_zero,zero_add,Function.comp_def] using! hh

theorem choose_smoothing (V D T : ℝ) (hs : 0 < σ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (_ : 0 < k) (c ε : ℝ) (F : Finset (Msg L)),
      Tiny L c ∧ S.ProbeNet ε F ∧ ∀ (m : ℕ) (v d t : ℝ),
        σ*n ≤ m → v ≤ n*V → d ∈ Set.Icc 0 D → t ∈ Set.Icc 0 T →
        S.smoothedError n m k F.card v d t c ε ≤ δ := by
  let ε := δ/4
  have hp : 0 < ε := by unfold ε; positivity
  obtain ⟨a,ha,hhalf,hb⟩ := small_factor hp (2*S.upper^2)
  let c := min a (qreal L)⁻¹
  have hc : Tiny L c := ⟨lt_min ha (inv_pos.mpr (qpos L)),(min_le_left _ _).trans hhalf,min_le_right _ _⟩
  have hsmall : 2*c*S.upper^2 < ε := by
    have h := mul_le_mul_of_nonneg_right (show c ≤ a from min_le_left _ _) (sq_nonneg S.upper)
    linarith
  obtain ⟨F,hF⟩ := S.finite_probes hp
  obtain ⟨ρ,hr,hr',hb'⟩ := small_factor hp (F.card/(2*c)*(2*(2/σ*(4*S.upper^2))))
  have hl : F.card/(2*c)*(2*(2*ρ/σ*(4*S.upper^2))) + 2*c*S.upper^2 + ε < δ := by
    rw [show F.card/(2*c)*(2*(2*ρ/σ*(4*S.upper^2))) = ρ * (F.card/(2*c)*(2*(2/σ*(4*S.upper^2)))) by ring]
    unfold ε at *
    linarith
  have he := (S.envelope_limit V D T c ε ρ hs F.card).eventually_le_const hl
  filter_upwards [he,count_scale hr hr',eventually_gt_atTop 0] with n hn hkn hn'
  obtain ⟨k,hk,hk',hlk,huk⟩ := hkn
  let : NeZero n := ⟨hn'.ne'⟩
  refine ⟨k,hk,c,ε,F,hc,hF,?_⟩
  intro m v d t hm hv hd ht
  exact (S.smooth_envelope F.card ε hc.pos hr hs ht.1 ht.2 hv hd.2 hd.1 hm hk' hlk huk).trans hn

variable [DecidableEq L]

theorem smooth_consistency (V D T : ℝ) (hs : 0 < σ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {Y : Type u} [Fintype Y] (B : Signal (Labels n L) Y)
      {j m : ℕ} [NeZero m] {v d t : ℝ} (s : Small (t/n) S.upper),
      σ*n ≤ m → v ≤ n*V → d ∈ Set.Icc 0 D → t ∈ Set.Icc 0 T →
      (∀ i : Fin m, (S.padded B (j+i.val)).Stable v d) →
      S.Hamiltonian (S.smoothLaw B s j m) - S.smoothSlope B j m t ≤ δ := by
  filter_upwards [S.choose_smoothing V D T hs hδ] with n hn
  obtain ⟨k,hk,c,ε,F,hc,hF,he⟩ := hn
  let : NeZero k := ⟨hk.ne'⟩
  intro _ Y _ B j m _ v d t s hm hv hd ht hB
  have h := S.smooth_local B s hc hF j m k hB
  rw [abs_sub_comm] at h
  refine (sub_le_sub ?_ le_rfl).trans (((le_abs_self _).trans h).trans (he m v d t hm hv hd ht))
  apply S.ordered_jensen
  intro a b
  exact (le_total (j+a.val) (j+b.val)).imp (S.window_order B s) (S.window_order B s)

end Sym
end Astra
