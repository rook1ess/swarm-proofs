module

public import Astra.Coexist

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {t : ℝ}

/-- The quantitative estimate for the graph. It follows from `Sym.uniform_kl`. -/
def RateAt (t : ℝ) := ∃ B : ℝ, S.Approx S.F t B

theorem high_classification (ht : 0 < t) (h : S.RateAt t) :
    (S.High t ↔ 0 < S.F t) ∧ (0 < S.F t ↔ S.threshold < t) := by
  obtain ⟨_,hb⟩ := h
  exact ⟨S.high_iff_of_approx ht hb,S.positive_iff ht⟩

theorem critical_probability (hks : S.threshold*S.r^2 < 1) (h : S.RateAt S.threshold) :
    ¬S.High S.threshold ∧ S.Mean S.threshold ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀,
      0 < liminf (fun k : ℕ => S.opt (k+1) S.threshold δ) atTop ∧
      limsup (fun k : ℕ => S.opt (k+1) S.threshold δ) atTop < 1 := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨c,hc,hg⟩ := S.critical_growth hks
  exact S.critical_of_rate S.threshold_pos hc S.at_threshold hB hg

theorem below_threshold (ht : 0 < t) (hlt : t < S.threshold) (h : S.RateAt S.threshold) :
    S.Trivial t ∧ ¬S.High t ∧ ¬S.Mean t := by
  obtain ⟨B,hB⟩ := h
  have hd := S.approx_tendsto hB
  rw [S.at_threshold] at hd
  exact S.below ht hlt hd

theorem above_threshold (hlt : S.threshold < t)
    (h : Tendsto (fun k : ℕ => S.D (k+1) t) atTop (𝓝 (S.F t))) :
    S.High t ∧ S.Mean t := by
  have ht := S.threshold_pos.trans hlt
  have hh := S.high_of_positive ht ((S.positive_iff ht).mpr hlt) h
  exact ⟨hh,S.high_mean hh⟩

theorem mean_classification (ht : 0 < t) (hks : S.threshold*S.r^2 < 1)
    (h : S.RateAt S.threshold)
    (hd : Tendsto (fun k : ℕ => S.D (k+1) t) atTop (𝓝 (S.F t))) :
    (S.Mean t ↔ S.threshold ≤ t) ∧
    (S.Mean t ↔ ∃ μ : Law L, S.Fixed t μ ∧ μ ≠ trivialLaw L ∧ 0 ≤ S.Φ t μ) := by
  have he : S.Mean t ↔ S.threshold ≤ t := by
    constructor
    · exact fun hm => le_of_not_gt fun hl => (S.below_threshold ht hl h).2.2 hm
    · intro hle
      rcases hle.eq_or_lt with he|hl
      · subst t
        exact (S.critical_probability hks h).2.1
      · exact (S.above_threshold hl hd).2
  exact ⟨he,he.trans (S.nonnegative_fixed_iff ht hks).symm⟩

end Astra.Sym
