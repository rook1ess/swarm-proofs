module

public import Astra.Relabel

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter
variable {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] {z : ℝ} {μ ν : Law L}

/-- With probability z the root is revealed perfectly. -/
def seed (hz : z ∈ Set.Icc (0 : ℝ) 1) (μ : Law L) : Law L :=
  ⟨ENNReal.ofReal (1-z) • μ.toMeasure + ENNReal.ofReal z • (reveal L).toMeasure, by
    constructor
    rw [add_apply,smul_apply,smul_apply,measure_univ,measure_univ,smul_eq_mul,
      smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.mpr hz.2) hz.1,
      sub_add_cancel, ENNReal.ofReal_one]⟩

theorem seed_int (hz : z ∈ Set.Icc (0 : ℝ) 1) (μ : Law L)
    {f : Msg L → ℝ} (hf : Continuous f) :
    (∫ v, f v ∂(seed hz μ).toMeasure) =
      (1-z)*(∫ v, f v ∂μ.toMeasure) + z*(∫ v, f v ∂(reveal L).toMeasure) := by
  change (∫ v, f v ∂(ENNReal.ofReal (1-z) • μ.toMeasure +
      ENNReal.ofReal z • (reveal L).toMeasure)) = _
  rw [integral_add_measure ((compact_int hf).smul_measure ENNReal.ofReal_ne_top)
    ((compact_int hf).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr hz.2),
    ENNReal.toReal_ofReal hz.1, smul_eq_mul,smul_eq_mul]

theorem seed_centered (hz : z ∈ Set.Icc (0 : ℝ) 1) (hm : Centered μ) : Centered (seed hz μ) := by
  intro a
  rw [seed_int hz μ (coord_cont a), hm a,reveal_centered a]
  ring

theorem seed_invariant (hz : z ∈ Set.Icc (0 : ℝ) 1) (hm : Invariant μ) :
    Invariant (seed hz μ) := by
  intro σ f hf
  rw [seed_int hz μ (f := fun u => f (relabel σ u)) (hf.comp (relabel_cont σ)),
    seed_int hz μ hf,hm σ f hf,invariant_reveal σ f hf]

theorem seed_cont (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (seed (L := L) hz) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  simp only [seed_int hz _ f.continuous]
  exact (continuous_const.mul (law_cont f.continuous)).add continuous_const

theorem seed_mono (hz : z ∈ Set.Icc (0 : ℝ) 1) (h : Refines μ ν) :
    Refines (seed hz μ) (seed hz ν) := by
  intro f hf
  rw [seed_int hz μ hf.1, seed_int hz ν hf.1]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ hf) (sub_nonneg.mpr hz.2)) le_rfl

theorem seed_more (hz : z ∈ Set.Icc (0 : ℝ) 1) (hm : Centered μ) :
    Refines μ (seed hz μ) := by
  intro f hf
  rw [seed_int hz μ hf.1]
  linarith [mul_le_mul_of_nonneg_left (refines_reveal hm f hf) hz.1]

namespace Sym
variable (S : Sym L) {t s : ℝ}

def noisy (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1) (μ : Balanced L) : Balanced L :=
  ⟨seed hz (S.iterateBP ht μ).val, seed_centered hz (S.iterateBP ht μ).property⟩

theorem noisy_cont (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (S.noisy ht hz) :=
  Continuous.subtype_mk ((seed_cont hz).comp (continuous_subtype_val.comp (S.bp_continuous ht))) _

theorem noisy_invariant (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1) (μ : Balanced L)
    (h : Invariant μ.val) : Invariant (S.noisy ht hz μ).val :=
  seed_invariant hz (S.bp_invariant ht μ.property h)

theorem noisy_inc (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {μ ν : Balanced L} (h : Refines μ.val ν.val) :
    Refines (S.noisy ht hz μ).val (S.noisy ht hz ν).val :=
  seed_mono hz (S.bp_mono ht μ.property ν.property h)

theorem noisy_density (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (μ : Balanced L) :
    Refines (S.noisy hs hz μ).val (S.noisy ht hz μ).val :=
  seed_mono hz (S.density_mono μ.property hs ht hst)

theorem seed_coupling (hz : z ∈ Set.Icc (0 : ℝ) 1) (μ ν : Law L) :
    S.coupling (seed hz μ) ν = (1-z)*S.coupling μ ν + z*S.coupling (reveal L) ν :=
  seed_int hz μ (S.probe_cont ν)

def scoreSeed (t z : ℝ) (μ : Balanced L) :=
  S.Φ t μ.val + t*z*S.coupling μ.val (reveal L)

theorem scoreSeed_cont (ht : 0 ≤ t) (z : ℝ) : Continuous (S.scoreSeed t z) :=
  (S.Φ_continuous ht).add (continuous_const.mul
    (S.coupling_continuous.comp (continuous_subtype_val.prodMk continuous_const)))

theorem noisy_ascent (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1) (x : Balanced L)
    (ho : Refines x.val (S.noisy ht hz x).val) :
    S.scoreSeed t z x ≤ S.scoreSeed t z (S.noisy ht hz x) := by
  let y := S.noisy ht hz x
  let m := (S.iterateBP ht x).val
  have h₀ : Refines x.val y.val := ho
  have hψ : t * (S.coupling m y.val - S.coupling m x.val) ≤ S.ψ t y.val - S.ψ t x.val :=
    S.ψ_support ht x.property y.property (Or.inl h₀)
  have hc : Centered m := (S.iterateBP ht x).property
  have h₁ := S.coupling_inc h₀ hc
  rw [S.coupling_comm _ m,S.coupling_comm _ m] at h₁
  have h₂ := S.ordered_square (Or.inl h₀)
  rw [S.coupling_comm x.val y.val] at h₂
  have he (ν : Law L) : S.coupling y.val ν =
      (1-z)*S.coupling m ν + z*S.coupling (reveal L) ν := S.seed_coupling hz m ν
  rw [he y.val,he x.val] at h₂
  rw [S.coupling_comm (reveal L) _,S.coupling_comm (reveal L) _] at h₂
  change S.scoreSeed t z x ≤ S.scoreSeed t z y
  unfold scoreSeed Φ
  rw [he y.val,S.coupling_comm (reveal L) y.val]
  linarith [mul_le_mul_of_nonneg_left h₂ ht,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg ht hz.1)]

end Sym
end Astra
