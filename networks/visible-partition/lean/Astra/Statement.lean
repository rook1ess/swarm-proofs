module

public import Astra.StrictKS

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology

namespace Sym
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)

/-- Uniform square-root rate for the graph KL, including the moving-density window. -/
def UniformKL : Prop :=
  ∀ T : ℝ, 0 < T → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
    |Real.sqrt (k+1 : ℕ) * (S.D (k+1) t - S.F t)| ≤ B

def SymmetricOptimum (t : ℝ) : Prop :=
  ∃ μ : Law L, Invariant μ ∧ S.Fixed t μ ∧ S.Φ t μ = S.F t

/-- Unconditional fixed-point statements, independent of finite graphs. -/
theorem variational_phase (hq : 5 ≤ Fintype.card L) (t : ℝ) (ht : 0 < t) :
    (S.r⁻¹ ≤ S.threshold ∧ S.threshold < (S.r^2)⁻¹) ∧
    (∃ μ : Law L, S.Fixed t μ ∧ S.Φ t μ = S.F t) ∧
    (0 < S.F t ↔ S.threshold < t) ∧
    ((∃ μ : Law L, S.Fixed t μ ∧ 0 < S.Φ t μ) ↔ S.threshold < t) ∧
    ((∃ μ : Law L, S.Fixed t μ ∧ μ ≠ trivialLaw L ∧ 0 ≤ S.Φ t μ) ↔ S.threshold ≤ t) ∧
    (t < S.threshold → ∀ μ : Law L, S.Fixed t μ → μ ≠ trivialLaw L → S.Φ t μ < 0) ∧
    (t = S.threshold →
      (∃ μ : Law L, S.Fixed t μ ∧ μ ≠ trivialLaw L ∧ S.Φ t μ = 0) ∧
      ∀ μ : Law L, S.Fixed t μ → S.Φ t μ ≤ 0) :=
  ⟨S.threshold_bounds hq,S.attained ht.le,S.positive_iff ht,S.positive_fixed_iff ht,
    S.nonnegative_fixed_iff ht (S.strict_KS hq),fun h _ => S.below_negative ht h,
    fun he => by subst t; exact S.critical_fixed hq⟩

theorem rate_of_uniform (h : S.UniformKL) {t : ℝ} (ht : 0 < t) : S.RateAt t := by
  obtain ⟨B,_,hb⟩ := h (t+1) (by linarith)
  exact ⟨B,hb.mono fun k hk u hu => hk u ⟨ht.le.trans hu.1, hu.2⟩⟩

/-- All recovery clauses, kept separate from the graph-to-potential estimate. -/
def RecoveryAt (t : ℝ) : Prop :=
  (S.High t ↔ 0 < S.F t) ∧
  (S.High t ↔ S.threshold < t) ∧
  (S.Mean t ↔ S.threshold ≤ t) ∧
  (S.Mean t ↔ ∃ μ : Law L, S.Fixed t μ ∧ μ ≠ trivialLaw L ∧ 0 ≤ S.Φ t μ) ∧
  (t < S.threshold → S.Trivial t) ∧
  (t = S.threshold → ¬ S.High t ∧ S.Mean t ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀,
      0 < liminf (fun k : ℕ => S.opt (k+1) t δ) atTop ∧
      limsup (fun k : ℕ => S.opt (k+1) t δ) atTop < 1) ∧
  (S.threshold < t → S.High t ∧ S.Mean t)

theorem recovery_of_uniform (hq : 5 ≤ Fintype.card L) (h : S.UniformKL)
    (t : ℝ) (ht : 0 < t) : S.RecoveryAt t := by
  have hcrit := S.rate_of_uniform h S.threshold_pos
  have ht' := S.rate_of_uniform h ht
  obtain ⟨hh,hpos⟩ := S.high_classification ht ht'
  obtain ⟨_,he⟩ := ht'
  have hd := S.approx_tendsto he
  obtain ⟨hm,hm'⟩ := S.mean_classification ht (S.strict_KS hq) hcrit hd
  exact ⟨hh,hh.trans hpos,hm,hm',fun hlt => (S.below_threshold ht hlt hcrit).1,
    fun heq => by subst t; exact S.critical_probability (S.strict_KS hq) hcrit,
    fun hlt => S.above_threshold hlt hd⟩

end Sym

def Rates.sym (r : Rates) (q : ℕ) (hq : 0 < q) : Sym (Fin q) :=
  ⟨r.lam q,r.lam_mem _ hq⟩

theorem Rates.sym_model (r : Rates) (q : ℕ) [NeZero q] [Nontrivial (Fin q)] :
    (r.sym q (Nat.pos_of_ne_zero (NeZero.ne q))).model = r.model (Fin q) := by
  simp [sym,Sym.model,model]

/-- The main theorem with the original rates quantified. `Astra.main` proves it. -/
def MainClaim : Prop :=
  ∀ (q : ℕ) (hq : 5 ≤ q) (r : Rates),
    letI : NeZero q := ⟨by omega⟩
    letI : Nontrivial (Fin q) := (Fintype.one_lt_card_iff_nontrivial).mp (by simp; omega)
    let S := r.sym q (by omega)
    let d := r.degree q
    S.r⁻¹ ≤ S.threshold ∧ S.threshold < (S.r^2)⁻¹ ∧
    (∀ t : ℝ, 0 ≤ t → (Tendsto (fun k : ℕ => S.D (k+1) t) atTop (𝓝 (S.F t)) ∧
      S.SymmetricOptimum t)) ∧
    (0 < S.F d ↔ S.threshold < d) ∧ S.RecoveryAt d ∧
    (S.Mean d ↔ ∃ μ : Law (Fin q), Invariant μ ∧ S.Fixed d μ ∧ μ ≠ trivialLaw (Fin q) ∧ 0 ≤ S.Φ d μ) ∧
    (d < S.threshold → ∀ μ : Law (Fin q), S.Fixed d μ → μ ≠ trivialLaw (Fin q) → S.Φ d μ < 0) ∧
    (d = S.threshold →
      (∃ μ : Law (Fin q), S.Fixed d μ ∧ μ ≠ trivialLaw (Fin q) ∧ S.Φ d μ = 0) ∧
      ∀ μ : Law (Fin q), S.Fixed d μ → S.Φ d μ ≤ 0)

end Astra
