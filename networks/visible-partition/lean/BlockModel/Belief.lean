module
public import Mathlib.Topology.TietzeExtension
public import BlockModel.Bridge

/-!
# Belief propagation in the statement and in the proof

The statement tests the equation of belief propagation on continuous functions, the proof uses an
equality of Borel measures on the simplex. The threshold of the statement is the infimum of the mean
degrees with an informative solution of non-negative potential, that of the proof the infimum of the
mean degrees at which the largest potential is positive.
-/

@[expose] public section
noncomputable section
namespace BlockModel
open Finset Filter Topology MeasureTheory
open scoped Classical Nat BoundedContinuousFunction
open Astra (FiniteLaw Sym)

variable {q : ℕ} [Nontrivial (Fin q)] {lam d : ℝ} (h₀ : 0 < lam) (h₁ : lam < 1)

section reports
variable {k : ℕ}

omit [Nontrivial (Fin q)] in
theorem likelihood_eq (u : Fin k → Vec q) (a : Fin q) :
    likelihood lam u a = (sym q h₀ h₁).branch a u := by
  unfold likelihood Astra.Sym.branch Astra.Sym.row
  rw [qreal_eq]
  rfl

omit [Nontrivial (Fin q)] in
theorem total_eq (u : Fin k → Vec q) : total lam u = (sym q h₀ h₁).norm u := by
  unfold total Astra.Sym.norm
  rw [qreal_eq]
  simp only [likelihood_eq h₀ h₁]

theorem posterior_eq (u : Fin k → Vec q) :
    posterior lam u = ((sym q h₀ h₁).root u).val := by
  funext a
  unfold posterior
  rw [likelihood_eq h₀ h₁, total_eq h₀ h₁]
  change _ = (sym q h₀ h₁).branch a u / (Astra.qreal (Fin q) * (sym q h₀ h₁).norm u)
  rw [qreal_eq]

end reports

theorem poisson_eq (f : ℕ → ℝ) : poisson d f = ∑' k, Astra.pois d k * f k := rfl

/-- A probability measure of the statement as a law of the proof. -/
def law (μ : Measure (Vec q)) (h : IsProbabilityMeasure μ) : Astra.Law (Fin q) := ⟨μ, h⟩

theorem test_eq (hd : 0 ≤ d) {μ : Measure (Vec q)} (h : IsProbabilityMeasure μ)
    (hc : Astra.Centered (law μ h)) {g : (Fin q → ℝ) → ℝ} (hg : Continuous g) :
    (poisson d fun k => ∫ u : Fin k → Vec q, total lam u * g (posterior lam u)
      ∂Measure.pi fun _ => μ) = ∫ u, g u.1 ∂(sym q h₀ h₁).BP d (law μ h) := by
  refine Eq.trans ?_ ((sym q h₀ h₁).bp_int hd hc (f := fun u => g u.val)
    (hg.comp continuous_subtype_val)).symm
  rw [poisson_eq]
  refine tsum_congr fun k => congrArg (Astra.pois d k * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change total lam u * g (posterior lam u) = _
  rw [total_eq h₀ h₁, posterior_eq h₀ h₁]

omit [Nontrivial (Fin q)] in
theorem centered_iff {μ : Measure (Vec q)} (h : IsProbabilityMeasure μ) :
    (∀ a, ∫ u, u.1 a ∂μ = 1 / q) ↔ Astra.Centered (law μ h) := by
  unfold Astra.Centered
  rw [qreal_eq]
  simp only [one_div]
  rfl

theorem fixed_iff (hd : 0 ≤ d) (μ : Measure (Vec q)) :
    IsFixed q lam d μ ↔ ∃ h : IsProbabilityMeasure μ, (sym q h₀ h₁).Fixed d (law μ h) := by
  constructor
  · rintro ⟨h, hm, hg⟩
    have hc := (centered_iff h).mp hm
    refine ⟨h, hc, ?_⟩
    have : IsProbabilityMeasure ((sym q h₀ h₁).BP d (law μ h)) :=
      (sym q h₀ h₁).bp_prob hd hc
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have he : IsClosedEmbedding (Subtype.val : Astra.Msg (Fin q) → Fin q → ℝ) :=
      continuous_subtype_val.isClosedEmbedding Subtype.val_injective
    obtain ⟨g, hgf⟩ := f.toContinuousMap.exists_extension he
    have hv (u : Astra.Msg (Fin q)) : g u.val = f u := congrArg (fun F => F u) hgf
    have h' := (hg g g.continuous).trans (test_eq h₀ h₁ hd h hc g.continuous)
    calc ∫ u, f u ∂(sym q h₀ h₁).BP d (law μ h)
        = ∫ u, g u.val ∂(sym q h₀ h₁).BP d (law μ h) := by simp only [hv]
      _ = ∫ u, g u.1 ∂μ := h'.symm
      _ = ∫ u, f u ∂(law μ h).toMeasure := integral_congr_ae (Eventually.of_forall hv)
  · rintro ⟨h, hc, hb⟩
    refine ⟨h, (centered_iff h).mpr hc, fun g hg => ?_⟩
    rw [test_eq h₀ h₁ hd h hc hg, hb]
    rfl

omit [Nontrivial (Fin q)] in
theorem potential_eq {μ : Measure (Vec q)} (h : IsProbabilityMeasure μ) :
    potential q lam d μ = (sym q h₀ h₁).Φ d (law μ h) := by
  unfold potential Astra.Sym.Φ Astra.Sym.ψ Astra.Sym.coupling
  rw [Astra.pois_expect, poisson_eq]
  congr 1
  · refine tsum_congr fun k => congrArg (Astra.pois d k * ·) ?_
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change Λ (total lam u) = Astra.Λ ((sym q h₀ h₁).norm u)
    rw [total_eq h₀ h₁]
    rfl
  · refine congrArg (d / 2 * ·) ?_
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change Λ (1 + lam * (q * ∑ a, u.1 a * v.1 a - 1)) =
      Astra.Λ (1 + lam * (Astra.qreal (Fin q) * ∑ a, u.1 a * v.1 a - 1))
    rw [qreal_eq]
    rfl

theorem informative_iff {μ : Measure (Vec q)} (h : IsProbabilityMeasure μ) :
    Informative μ ↔ law μ h ≠ Astra.trivialLaw (Fin q) := by
  have ho (u : Vec q) : (∀ a, u.1 a = 1 / q) ↔ u = Astra.origin (Fin q) := by
    constructor
    · intro hu
      refine Subtype.ext (funext fun a => ?_)
      change u.1 a = (Astra.qreal (Fin q))⁻¹
      rw [hu a, qreal_eq, one_div]
    · rintro rfl a
      change (Astra.qreal (Fin q))⁻¹ = _
      rw [qreal_eq, one_div]
  unfold Informative
  simp only [ho]
  refine not_congr ⟨fun hu => ?_, fun he => ?_⟩
  · refine ProbabilityMeasure.toMeasure_injective ?_
    change μ = Measure.dirac (Astra.origin (Fin q))
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_dirac, integral_congr_ae (hu.mono fun u hu => congrArg f hu)]
    simp
  · have e : μ = Measure.dirac (Astra.origin (Fin q)) :=
      congrArg (fun ν : Astra.Law (Fin q) => ν.toMeasure) he
    rw [e]
    exact (ae_dirac_iff (measurableSet_eq)).mpr rfl

theorem F_eq (hd : 0 ≤ d) : F q lam d = (sym q h₀ h₁).F d := by
  unfold F Astra.Sym.F Astra.Sym.values
  congr 1
  ext x
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨h, hf⟩ := (fixed_iff h₀ h₁ hd μ).mp hμ
    exact ⟨law μ h, hf, (potential_eq h₀ h₁ h).symm⟩
  · rintro ⟨μ, hf, rfl⟩
    exact ⟨μ.toMeasure, (fixed_iff h₀ h₁ hd _).mpr ⟨μ.2, hf⟩, potential_eq h₀ h₁ μ.2⟩

theorem solution_iff (hq : 5 ≤ q) (hd : 0 < d) :
    (∃ μ, IsFixed q lam d μ ∧ Informative μ ∧ 0 ≤ potential q lam d μ) ↔
      (sym q h₀ h₁).threshold ≤ d := by
  rw [← (sym q h₀ h₁).nonnegative_fixed_iff hd
    ((sym q h₀ h₁).strict_KS (by rwa [Fintype.card_fin]))]
  constructor
  · rintro ⟨μ, hμ, hi, hp⟩
    obtain ⟨h, hf⟩ := (fixed_iff h₀ h₁ hd.le μ).mp hμ
    refine ⟨law μ h, hf, (informative_iff h).mp hi, ?_⟩
    rwa [← potential_eq h₀ h₁ h]
  · rintro ⟨μ, hf, hn, hp⟩
    refine ⟨μ.toMeasure, (fixed_iff h₀ h₁ hd.le _).mpr ⟨μ.2, hf⟩,
      (informative_iff μ.2).mpr hn, hp.trans_eq (potential_eq h₀ h₁ μ.2).symm⟩

theorem threshold_eq (hq : 5 ≤ q) : threshold q lam = (sym q h₀ h₁).threshold := by
  have h := (sym q h₀ h₁).threshold_pos
  have e : {d | 0 < d ∧ ∃ μ, IsFixed q lam d μ ∧ Informative μ ∧ 0 ≤ potential q lam d μ} =
      Set.Ici (sym q h₀ h₁).threshold := by
    ext d
    constructor
    · rintro ⟨hd, hμ⟩
      exact (solution_iff h₀ h₁ hq hd).mp hμ
    · intro hd
      exact ⟨h.trans_le hd, (solution_iff h₀ h₁ hq (h.trans_le hd)).mpr hd⟩
  unfold threshold
  rw [e, csInf_Ici]

end BlockModel
