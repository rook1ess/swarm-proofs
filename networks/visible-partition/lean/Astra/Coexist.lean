module

public import Astra.Joint

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {R δ t : ℝ}

def band (R δ : ℝ) := {x : Domain L R |
  S.jointBP R x = x.2 ∧ 0 ≤ S.jointΦ R x ∧ δ ≤ spread x.2.val}

omit [DecidableEq L] in
theorem band_compact (R δ : ℝ) : IsCompact (S.band R δ) := by
  have h₁ := isClosed_eq (S.jointBP_cont R) (continuous_snd (X := Set.Icc (0:ℝ) R))
  have h₂ := isClosed_le continuous_const (S.jointΦ_cont R) (f := fun _ => 0)
  have h₃ : IsClosed {x : Domain L R | δ ≤ spread x.2.val} :=
    isClosed_le continuous_const (spread_cont.comp (continuous_subtype_val.comp continuous_snd))
  exact (h₁.inter (h₂.inter h₃)).isCompact

/-- A closed class of optimizers persists at coexistence, with positive spread. -/
theorem coexist_in (P : Balanced L → Prop) (hcP : IsClosed {x | P x})
    (hopt : ∀ t, S.threshold < t →
      ∃ x : Balanced L, P x ∧ S.Fixed t x.val ∧ S.Φ t x.val = S.F t)
    (hks : S.threshold * S.r^2 < 1) :
    ∃ x : Balanced L, P x ∧ S.Fixed S.threshold x.val ∧ x.val ≠ trivialLaw L ∧
      S.Φ S.threshold x.val = 0 := by
  let R := (S.threshold + 1/S.r^2)/2
  have hr := pow_pos S.hr.1 2
  have h₀ := (lt_div_iff₀ hr).mpr hks
  have hR : S.threshold < R := by unfold R; linarith
  have hs : R*S.r^2 < 1 := (lt_div_iff₀ hr).mp (by unfold R; linarith)
  obtain ⟨δ,hδ,hgap⟩ := S.fixed_gap hs
  have hmem (t : ℝ) (ht : S.threshold < t) (htR : t ≤ R) :
      ∃ x ∈ S.band R δ, P x.2 ∧ x.1.val = t := by
    have ht' := S.threshold_pos.trans ht
    obtain ⟨μ,hP,hf,he⟩ := hopt t ht
    have hp := (S.positive_iff ht').mpr ht
    have hn : μ.val ≠ trivialLaw L := by
      intro h
      rw [h,S.potential_trivial] at he
      exact hp.ne he
    let x : Domain L R := (⟨t,ht'.le,htR⟩,μ)
    refine ⟨x,⟨?_,?_,hgap t ht'.le htR μ.val hf hn⟩,hP,rfl⟩
    · exact (S.iter_eq_iff ht'.le x.2).mpr hf
    · exact hp.le.trans_eq he.symm
  let A := {x : Domain L R | x ∈ S.band R δ ∧ P x.2 ∧ S.threshold ≤ x.1.val}
  have hc : IsCompact A := (S.band_compact R δ).inter_right
    ((hcP.preimage continuous_snd).inter
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)))
  have hne : A.Nonempty := by
    obtain ⟨x',hx',hp',he⟩ := hmem R hR le_rfl
    exact ⟨x',hx',hp',he.symm ▸ hR.le⟩
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hne
    (f := fun z => z.1.val) (continuous_subtype_val.comp continuous_fst).continuousOn
  have he : y.1.val = S.threshold := by
    apply le_antisymm _ hy.2.2
    by_contra! h
    obtain ⟨s,hs₁,hs₂⟩ := exists_between h
    obtain ⟨z,hz,hp,hze⟩ := hmem s hs₁ (hs₂.le.trans y.1.property.2)
    have hz' : z ∈ A := ⟨hz,hp,by rw [hze]; exact hs₁.le⟩
    have hle : y.1.val ≤ z.1.val := hmin hz'
    linarith
  have hf : S.Fixed y.1.val y.2.val := (S.iter_eq_iff _ _).mp hy.1.1
  have hp : 0 ≤ S.Φ y.1.val y.2.val := hy.1.2.1
  rw [he] at hf hp
  refine ⟨y.2,hy.2.1,hf,?_,le_antisymm (S.at_threshold_nonpos hf) hp⟩
  intro h
  have hs' := hy.1.2.2
  rw [h,trivial_spread] at hs'
  exact hδ.not_ge hs'

/-- Existence of a second maximizing law at the boundary as soon as the
    boundary lies strictly below KS. No finite-graph hypothesis is used. -/
theorem coexist (hks : S.threshold * S.r^2 < 1) :
    ∃ μ : Law L, S.Fixed S.threshold μ ∧ μ ≠ trivialLaw L ∧ S.Φ S.threshold μ = 0 := by
  have hopt (t : ℝ) (h : S.threshold < t) :
      ∃ x : Balanced L, True ∧ S.Fixed t x.val ∧ S.Φ t x.val = S.F t := by
    obtain ⟨μ,hf,he⟩ := S.attained (S.threshold_pos.trans h).le
    exact ⟨⟨μ,hf.1⟩,trivial,hf,he⟩
  obtain ⟨x,_,hx⟩ := S.coexist_in (fun _ => True) (by simp) hopt hks
  exact ⟨x.val,hx⟩

theorem critical_growth (hks : S.threshold*S.r^2 < 1) :
    ∃ c, 0 < c ∧ RightGrowth S.F S.threshold c := by
  obtain ⟨μ,hf,hn,he⟩ := S.coexist hks
  exact S.F_growth S.threshold_pos.le hf hn (he.trans S.at_threshold.symm)

theorem nonnegative_fixed_iff (ht : 0 < t) (hks : S.threshold*S.r^2 < 1) :
    (∃ μ : Law L, S.Fixed t μ ∧ μ ≠ trivialLaw L ∧ 0 ≤ S.Φ t μ) ↔ S.threshold ≤ t := by
  constructor
  · rintro ⟨μ,hf,hn,he⟩
    exact le_of_not_gt fun h => he.not_gt (S.below_negative ht h hf hn)
  · intro h
    rcases h.eq_or_lt with he|hl
    · subst t
      obtain ⟨μ,hf,hn,hp⟩ := S.coexist hks
      exact ⟨μ,hf,hn,hp.ge⟩
    · obtain ⟨μ,hf,hp⟩ := (S.positive_fixed_iff ht).mpr hl
      refine ⟨μ,hf,?_,hp.le⟩
      rintro rfl
      rw [S.potential_trivial] at hp
      exact lt_irrefl _ hp

end Astra.Sym
