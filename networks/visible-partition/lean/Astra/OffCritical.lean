module

public import Astra.GraphLimit
public import Astra.SymmetricPhase

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology

namespace Sym
variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t : ℝ}

theorem subcritical (ht : 0 < t) (h : t < S.threshold) :
    S.Trivial t ∧ ¬ S.High t ∧ ¬ S.Mean t := by
  have hd := S.graph_limit_succ S.threshold_pos.le
  rw [S.at_threshold] at hd
  exact S.below ht h hd

theorem supercritical (h : S.threshold < t) : S.High t ∧ S.Mean t :=
  S.above_threshold h (S.graph_limit_succ (S.threshold_pos.trans h).le)

theorem off_critical (hq : 5 ≤ Fintype.card L) (ht : 0 < t) (hne : t ≠ S.threshold) :
    S.RecoveryAt t := by
  have h₁ : S.High t ↔ S.threshold < t := by
    refine ⟨fun hh => ?_,fun hu => (S.supercritical hu).1⟩
    exact lt_of_not_ge (fun h => (S.subcritical ht (lt_of_le_of_ne h hne)).2.1 hh)
  have h₂ : S.Mean t ↔ S.threshold ≤ t := by
    refine ⟨fun hm => le_of_not_gt (fun h => (S.subcritical ht h).2.2 hm),?_⟩
    exact fun hu => (S.supercritical (lt_of_le_of_ne hu (Ne.symm hne))).2
  exact ⟨h₁.trans (S.positive_iff ht).symm,h₁,h₂,
    h₂.trans (S.nonnegative_fixed_iff ht (S.strict_KS hq)).symm,
    fun hl => (S.subcritical ht hl).1,fun he => (hne he).elim,fun hu => S.supercritical hu⟩

/-- The assertions at the transition, isolated from the graph limit. `Sym.boundary_law` proves them. -/
def Boundary : Prop :=
  ¬ S.High S.threshold ∧ S.Mean S.threshold ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀,
      0 < liminf (fun k : ℕ => S.opt (k+1) S.threshold δ) atTop ∧
      limsup (fun k : ℕ => S.opt (k+1) S.threshold δ) atTop < 1

theorem recovery_of_boundary (hq : 5 ≤ Fintype.card L) (ht : 0 < t) (hb : S.Boundary) :
    S.RecoveryAt t := by
  by_cases he : t = S.threshold
  · subst t
    have h₁ : S.High S.threshold ↔ S.threshold < S.threshold :=
      iff_of_false hb.1 (lt_irrefl _)
    have h₂ : S.Mean S.threshold ↔ S.threshold ≤ S.threshold := iff_of_true hb.2.1 le_rfl
    exact ⟨h₁.trans (S.positive_iff ht).symm,h₁,h₂,
      h₂.trans (S.nonnegative_fixed_iff ht (S.strict_KS hq)).symm,
      fun hl => (lt_irrefl _ hl).elim,fun _ => hb,fun hu => (lt_irrefl _ hu).elim⟩
  exact S.off_critical hq ht he

end Sym

/-- Unconditional theorem in the original parametrization, with the graph
    recovery clauses away from equality and the fixed-point clauses everywhere. -/
theorem original_rates (q : ℕ) (hq : 5 ≤ q) (r : Rates) :
    letI : NeZero q := ⟨by omega⟩
    letI : Nontrivial (Fin q) := (Fintype.one_lt_card_iff_nontrivial).mp (by simp; omega)
    let S := r.sym q (by omega)
    let d := r.degree q
    S.model = r.model (Fin q) ∧
    (S.r⁻¹ ≤ S.threshold ∧ S.threshold < (S.r^2)⁻¹) ∧
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun k : ℕ => S.D (k+1) t) atTop (𝓝 (S.F t)) ∧
      S.SymmetricOptimum t) ∧
    (0 < S.F d ↔ S.threshold < d) ∧
    ((∃ μ : Law (Fin q), Invariant μ ∧ S.Fixed d μ ∧ μ ≠ trivialLaw (Fin q) ∧ 0 ≤ S.Φ d μ) ↔
      S.threshold ≤ d) ∧
    (d ≠ S.threshold → S.RecoveryAt d) ∧
    (d < S.threshold → S.Trivial d ∧ ¬S.High d ∧ ¬S.Mean d ∧
      ∀ μ : Law (Fin q), S.Fixed d μ → μ ≠ trivialLaw (Fin q) → S.Φ d μ < 0) ∧
    (S.threshold < d → S.High d ∧ S.Mean d ∧
      ∃ μ : Law (Fin q), Invariant μ ∧ S.Fixed d μ ∧ 0 < S.Φ d μ) ∧
    (d = S.threshold →
      (∃ μ : Law (Fin q), Invariant μ ∧ S.Fixed d μ ∧ μ ≠ trivialLaw (Fin q) ∧ S.Φ d μ = 0) ∧
      ∀ μ : Law (Fin q), S.Fixed d μ → S.Φ d μ ≤ 0) := by
  let : NeZero q := ⟨by omega⟩
  let : Nontrivial (Fin q) := (Fintype.one_lt_card_iff_nontrivial).mp (by simp; omega)
  let S := r.sym q (by omega)
  let d := r.degree q
  have hd : 0 < d := r.degree_pos q (by omega)
  have hq' : 5 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  refine ⟨r.sym_model q,S.threshold_bounds hq',fun t ht => ⟨S.graph_limit_succ ht,
    S.symmetric_optimum ht⟩,S.positive_iff hd,S.symmetric_nonneg hq' hd,S.off_critical hq' hd,?_,?_,?_⟩
  · intro h
    obtain ⟨ha,hb,hc⟩ := S.subcritical hd h
    exact ⟨ha,hb,hc,fun _ => S.below_negative hd h⟩
  · intro h
    obtain ⟨μ,hi,hf,he⟩ := S.symmetric_optimum hd.le
    exact ⟨(S.supercritical h).1,(S.supercritical h).2,μ,hi,hf,
      ((S.positive_iff hd).mpr h).trans_eq he.symm⟩
  · intro he
    rw [he]
    exact ⟨S.symmetric_coexist hq',(S.critical_fixed hq').2⟩

theorem main_of_critical_rate
    (hr : ∀ (q : ℕ) (_ : 5 ≤ q) [Nontrivial (Fin q)] (S : Sym (Fin q)),
      S.RateAt S.threshold) : MainClaim :=
  main_of_graph_estimate fun q hq _ S => ⟨hr q hq S,fun _ => S.graph_limit_succ⟩

end Astra
