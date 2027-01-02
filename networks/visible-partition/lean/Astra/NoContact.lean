module

public import Astra.Objective

@[expose] public section
noncomputable section
namespace Astra.Comp
open Filter Topology

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L]
  {S : Sym L} {n m : ℕ} [NeZero n] [NeZero m]
  {t T β δ R σ C : ℝ} {j : ℕ}

namespace Side
variable (a : Side) (x : State S n)

theorem mark_diff {Z : Type} [Fintype Z] (D : Direction L Z)
    (hh : a.objective m β δ (x.add D) j t ≤ a.objective m β δ x j t + unitRate n^2)
    (he : (β+1)*unitRate n ≤ δ) :
    n * (a.raw (x.add D) t j - a.raw x t j) -
      n * (a.flip.smooth m (x.add D) t j - a.flip.smooth m x t j) ≤
        2*β*(2*t+x.mass) + δ := by
  have hn := zero_lt_one.trans_le (real_size n)
  unfold objective at hh
  rw [State.add_mass] at hh
  have hk : n*unitRate n^2 = unitRate n := by unfold unitRate; field_simp
  linarith [mul_le_mul_of_nonneg_left hh hn.le,wall_size β δ t x.mass n]

theorem no_touch (hb : 0 ≤ β) (hd : 0 < δ) (he : (β+1)*unitRate n ≤ δ)
    (ht : 0 < t) (hr : a.Upper x t j δ) (hl : a.flip.Lower m x t j δ)
    (hx : ∀ {Z : Type} [Fintype Z] (D : Direction L Z),
      a.objective m β δ (x.add D) j t ≤ a.objective m β δ x j t + unitRate n^2)
    (hz : ∀ u ∈ Set.Ico (0:ℝ) t, a.objective m β δ x j u ≤ a.objective m β δ x j t) :
    False := by
  obtain ⟨μ,hμ,hD,hf⟩ := hr
  obtain ⟨ν,hν,hE,hg⟩ := hl
  obtain ⟨Z,hZ,D,hcomp⟩ := S.separating_mark hμ hν
  have hM : S.Hamiltonian μ - S.Hamiltonian ν ≤ 2*β*(2*t+x.mass) + 2*δ := by
    linarith [a.mark_diff x D (hx D) he,hD D,hE D]
  have hleft : ∀ᶠ u in 𝓝[<] t, u ∈ Set.Ico 0 t := by
    filter_upwards [(lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with u hu hl
    exact ⟨hu.le,hl⟩
  obtain ⟨u,hu,h₁,h₂⟩ := (hleft.and (hf.and hg)).exists
  have hmax := hz u hu
  unfold objective at hmax
  have hd' := sub_pos.mpr hu.2
  have hw := wall_move (δ := δ) hb x.mass_pos hu
  linarith only [h₁,h₂,hmax,hw,mul_le_mul_of_nonneg_left hM hd'.le,mul_pos hd hd']

theorem no_maximum
    (hready : Ready S n R T (contactConst S.markBound σ) σ δ)
    (hs : 0 < σ) (hm : σ*n ≤ m) (hmn : m ≤ n) (hB : S.markBound/m ≤ δ)
    (hb : 0 < β) (hd : 0 < δ) (hR : 1 ≤ R)
    (hwall : 4*T*S.markBound ≤ β*(R-1)^2)
    (he : (β+1)*unitRate n ≤ δ) (he' : (R+6)*unitRate n*S.markBound ≤ δ)
    (hx : x.mass ≤ R) (hj : j ≤ 6*m) (ht : t ∈ Set.Icc 0 T)
    (hpos : δ < a.objective m β δ x j t)
    (h : ∀ y : State S n, y.mass ≤ R → ∀ i, i ≤ 6*m →
      a.objective m β δ y i t ≤ a.objective m β δ x j t + unitRate n^2)
    (hz : ∀ u ∈ Set.Icc 0 T, a.objective m β δ x j u ≤ a.objective m β δ x j t) :
    False := by
  have hr := S.regular_down hready.regular ht.2
  have hcap := a.obj_cap x hb.le hd.le ht.1 hr hx hj hmn he'
  have hbase : 0 ≤ β*x.mass^2 := by positivity
  have ht' : 0 < t := by
    rcases ht.1.eq_or_lt with h|h
    · subst t; linarith
    · exact h
  have hx' : x.mass ≤ R-1 := by
    by_contra! hp
    have hu := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hR) hp.le 2) hb.le
    linarith [mul_le_mul_of_nonneg_right ht.2 S.markBound_pos.le]
  have hs' := a.at_noise x ht.1 hr (h x hx)
  have hu := a.increments x ht.1 hr
  have hv := a.flip.increments x ht.1 hr
  have hp := S.markBound_pos
  have hj' := rival_interior hu hv hp.le hs'
  let w := rival m S.markBound (fun l => n*a.flip.raw x t l)
  have hC : 1 ≤ contactConst S.markBound σ := by
    unfold contactConst
    exact le_add_of_nonneg_left (by positivity)
  have hstep := hready.sub a x hx t ⟨ht',ht.2⟩ j hj' (by omega) w (diffSeq w)
    (rival_convex hv hp.le) (rival_lip hv hp.le hs hm)
    (fun i => (hs' i).trans (add_le_add_right (div_le_div_of_nonneg_right hC (Nat.cast_nonneg n)) _))
  have hsm := hready.sup a.flip x hx t ⟨ht',ht.2⟩ j (by omega) m hm hmn hB
  apply a.no_touch x hb.le hd he ht' hstep hsm
  · intro Z hZ D
    exact h _ (by rw [State.add_mass]; linarith [unitRate_le n]) _ hj
  · intro u hu'
    exact hz u ⟨hu'.1,hu'.2.le.trans ht.2⟩

end Side
end Astra.Comp
