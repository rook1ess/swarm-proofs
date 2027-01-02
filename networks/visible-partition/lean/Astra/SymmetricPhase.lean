module

public import Astra.Optimum

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology
namespace Sym
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)

theorem symmetric_coexist (hq : 5 ≤ Fintype.card L) :
    ∃ μ : Law L, Invariant μ ∧ S.Fixed S.threshold μ ∧ μ ≠ trivialLaw L ∧
      S.Φ S.threshold μ = 0 := by
  have hopt (t : ℝ) (h : S.threshold < t) :
      ∃ x : Balanced L, Invariant x.val ∧ S.Fixed t x.val ∧ S.Φ t x.val = S.F t := by
    obtain ⟨μ,hi,hf,he⟩ := S.symmetric_optimum (S.threshold_pos.trans h).le
    exact ⟨⟨μ,hf.1⟩,hi,hf,he⟩
  obtain ⟨x,hx⟩ := S.coexist_in (fun x => Invariant x.val) invariant_closed hopt (S.strict_KS hq)
  exact ⟨x.val,hx⟩

theorem symmetric_nonneg (hq : 5 ≤ Fintype.card L) {t : ℝ} (ht : 0 < t) :
    (∃ μ : Law L, Invariant μ ∧ S.Fixed t μ ∧ μ ≠ trivialLaw L ∧ 0 ≤ S.Φ t μ) ↔
      S.threshold ≤ t := by
  constructor
  · rintro ⟨μ,_,hf,hn,hp⟩
    exact (S.nonnegative_fixed_iff ht (S.strict_KS hq)).mp ⟨μ,hf,hn,hp⟩
  intro h
  rcases h.eq_or_lt with he|hl
  · subst t
    obtain ⟨μ,hi,hf,hn,hp⟩ := S.symmetric_coexist hq
    exact ⟨μ,hi,hf,hn,hp.ge⟩
  obtain ⟨μ,hi,hf,hp⟩ := S.symmetric_optimum ht.le
  have hpos := hp.symm ▸ (S.positive_iff ht).mpr hl
  refine ⟨μ,hi,hf,?_,le_of_lt hpos⟩
  intro htr
  rw [htr,S.potential_trivial] at hpos
  exact lt_irrefl _ hpos

/-- Only local quantitative control at the boundary is needed in addition to
    pointwise convergence of the simple graph KL. -/
def GraphEstimate : Prop :=
  S.RateAt S.threshold ∧
    ∀ t : ℝ, 0 ≤ t → Tendsto (fun k : ℕ => S.D (k+1) t) atTop (𝓝 (S.F t))

theorem graphEstimate_of_uniform (h : S.UniformKL) : S.GraphEstimate := by
  refine ⟨S.rate_of_uniform h S.threshold_pos,?_⟩
  intro t ht
  obtain ⟨B,_,hb⟩ := h (t+1) (by linarith)
  apply S.approx_tendsto (B := B)
  exact hb.mono fun k hk u hu => hk u ⟨ht.trans hu.1,hu.2⟩

theorem recovery_of_estimate (hq : 5 ≤ Fintype.card L) (h : S.GraphEstimate)
    {t : ℝ} (ht : 0 < t) : S.RecoveryAt t := by
  have hd := h.2 t ht.le
  have hcrit := S.critical_probability (S.strict_KS hq) h.1
  have hh : S.High t ↔ S.threshold < t := by
    constructor
    · intro hr
      rcases lt_trichotomy t S.threshold with hl|he|hu
      · exact ((S.below_threshold ht hl h.1).2.1 hr).elim
      · subst t; exact (hcrit.1 hr).elim
      · exact hu
    · exact fun hu => (S.above_threshold hu hd).1
  obtain ⟨hm,hm'⟩ := S.mean_classification ht (S.strict_KS hq) h.1 hd
  exact ⟨hh.trans (S.positive_iff ht).symm,hh,hm,hm',
    fun hl => (S.below_threshold ht hl h.1).1, fun he => he.symm ▸ hcrit,
    fun hu => S.above_threshold hu hd⟩

end Sym

theorem main_of_graph_estimate
    (hg : ∀ (q : ℕ) (_ : 5 ≤ q) [Nontrivial (Fin q)] (S : Sym (Fin q)), S.GraphEstimate) :
    MainClaim := by
  intro q hq r
  let : NeZero q := ⟨by omega⟩
  let : Nontrivial (Fin q) := (Fintype.one_lt_card_iff_nontrivial).mp (by simp; omega)
  let S := r.sym q (by omega)
  let d := r.degree q
  have hd : 0 < d := r.degree_pos q (by omega)
  have hq' : 5 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  have h := hg q hq S
  have hr := S.recovery_of_estimate hq' h hd
  obtain ⟨h₁,h₂⟩ := S.threshold_bounds hq'
  exact ⟨h₁,h₂,fun t ht => ⟨h.2 t ht,S.symmetric_optimum ht⟩, S.positive_iff hd,hr,
    hr.2.2.1.trans (S.symmetric_nonneg hq' hd).symm,
    fun hl _ => S.below_negative hd hl,
    fun he => by rw [he]; exact S.critical_fixed hq'⟩

end Astra
