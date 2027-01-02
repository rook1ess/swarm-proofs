module

public import Astra.Contact

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Binary FiniteLaw
universe u
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
  {n : ℕ} [NeZero n] {Y : Type u} [Fintype Y] (B : Signal (Labels n L) Y)
  {v d c ε t σ δ : ℝ} {T : Finset (Msg L)} (s : Small (t/n) S.upper)

def scaled (t : ℝ) (j : ℕ) := n * S.enrich (S.padded B j) t

theorem steps : Steps (S.scaled B t) (S.noiseSlope B s) := by
  refine ⟨S.noise_increasing B s,fun j => ?_⟩
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [scaled,scaled,← mul_sub,S.pad_step B s,mul_div_cancel₀ _ hn]

theorem point_control (hb : B.Stable v d) (hc : Tiny L c) (hT : S.ProbeNet ε T)
    (k m : ℕ) [NeZero k] [NeZero m]
    (hg : ∀ i : ℕ, 0 < i → S.gainNoise (S.data B s) i ≤ i*(4*S.upper^2)/m) :
    |S.enrichSlope B t - S.Hamiltonian (avgBelief (S.model.iid n) (S.data B s).send)| ≤
      S.smoothedError n m k T.card v d t c ε := by
  refine (S.local_bound B s hb hc hT k).trans ?_
  unfold smoothedError probeTax
  have h₁ := hg 1 one_pos
  simp only [Nat.cast_one,one_mul] at h₁
  have h₂ := hg k (Nat.pos_of_ne_zero (NeZero.ne k))
  have h := S.corrCost_pos
  have hp := hc.pos
  gcongr

theorem raw_consistency (V D T : ℝ) (hs : 0 < σ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {Y : Type u} [Fintype Y] (B : Signal (Labels n L) Y)
      {m : ℕ} [NeZero m] {v d t : ℝ} (s : Small (t/n) S.upper),
      σ*n ≤ m → v ≤ n*V → d ∈ Set.Icc 0 D → t ∈ Set.Icc 0 T →
      B.Stable v d → (∀ i : ℕ, 0 < i → S.gainNoise (S.data B s) i ≤ i*(4*S.upper^2)/m) →
      |S.enrichSlope B t - S.Hamiltonian (avgBelief (S.model.iid n) (S.data B s).send)| ≤ δ := by
  filter_upwards [S.choose_smoothing V D T hs hδ] with n hn
  obtain ⟨k,hk,c,ε,F,hc,hF,he⟩ := hn
  let : NeZero k := ⟨hk.ne'⟩
  intro _ Y _ B m _ v d t s hm hv hd ht hB hg
  exact (S.point_control B s hB hc hF k m hg).trans (he m v d t hm hv hd ht)

theorem contact_consistency (V D T C : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {Y : Type u} [Fintype Y] (B : Signal (Labels n L) Y)
      {j : ℕ} {v d t : ℝ} (s : Small (t/n) S.upper),
      0 < j → v ≤ n*V → d ∈ Set.Icc 0 D → t ∈ Set.Icc 0 T →
      (S.padded B j).Stable v d →
      ∀ (w b : ℕ → ℝ), Steps w b →
      (∀ i k : ℕ, b (i+k)-b i ≤ k*(C/n)) →
      (∀ i, S.scaled B t i - w i ≤ S.scaled B t j - w j + C/n) →
      |S.enrichSlope (S.padded B j) t - S.Hamiltonian (S.windowLaw B s j)| ≤ δ := by
  have hu := zero_lt_one.trans_le S.upper_ge
  obtain ⟨ρ,hr,hr',he⟩ := small_factor (show 0 < 4*S.upper^2 by positivity) (2*(9*C))
  filter_upwards [S.raw_consistency V D T hr hδ,count_scale hr hr'] with n hc hn
  obtain ⟨m,hp,_,hm,hm'⟩ := hn
  let : NeZero m := ⟨hp.ne'⟩
  intro nn Y _ B j v d t s hj hv hd ht hb w b hw hl h
  apply hc (S.padded B j) s hm hv hd ht hb
  intro i hi
  rw [S.noise_gain B s j i]
  have he' := contact_steps (S.steps B s) hw hj (by positivity) (show 0 ≤ C/n by positivity) h hl hi
  refine he'.trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hp' : (0:ℝ) < m := by exact_mod_cast hp
  have hnn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff₀ hnn hp']
  linarith [mul_le_mul_of_nonneg_right hm' hC.le,mul_le_mul_of_nonneg_right he.le hnn.le]

end Astra.Sym
