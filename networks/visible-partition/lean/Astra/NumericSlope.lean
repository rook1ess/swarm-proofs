module

public import Astra.RadiusEnergy
public import Astra.SymmetricPhase

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Equiv

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

namespace Sym
variable (S : Sym L) {t : ℝ}

theorem numeric_slope (hq : 5 ≤ Fintype.card L) :
    ∃ μ : Law L, Invariant μ ∧ S.Fixed S.threshold μ ∧ S.Φ S.threshold μ = 0 ∧
      S.r^2*(1-S.threshold*S.r^2)^2 ≤ 64*qreal L^3*S.Hamiltonian μ := by
  obtain ⟨ν,hi,hf,hn,he⟩ := S.symmetric_coexist hq
  refine ⟨ν,hi,hf,he,?_⟩
  have hq' : 5 ≤ qreal L := by unfold qreal; exact_mod_cast hq
  have hk := S.strict_KS hq
  have hh := S.fixed_signal_bound hq' hi S.threshold_pos.le hf hn hk.le
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hk.le) hh 2
  have ha := S.signal_energy hq' hi hf.1
  have hb := mul_le_mul_of_nonneg_left hs (sq_nonneg S.r)
  have hc := mul_le_mul_of_nonneg_left ha (sq_nonneg (7*qreal L))
  have hd := mul_le_mul_of_nonneg_right (show 294 ≤ 64*qreal L by linarith)
    (mul_nonneg (sq_nonneg (qreal L)) (show 0 ≤ S.Hamiltonian ν from div_nonneg (S.coupling_nonneg ν ν) (by norm_num)))
  linarith only [hb,hc,hd]

/-- The explicit right slope needed for the grid test. -/
theorem numeric_growth (hq : 5 ≤ Fintype.card L) (ht : S.threshold ≤ t) :
    S.r^2*(1-S.threshold*S.r^2)^2*(t-S.threshold) ≤ 64*qreal L^3*S.F t := by
  obtain ⟨ν,_,hf,he,hs⟩ := S.numeric_slope hq
  have hh := S.F_support (S.threshold_pos.le.trans ht) S.threshold_pos.le hf
  rw [he,zero_add] at hh
  have := qpos L
  unfold Hamiltonian at hs
  linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 64*qreal L^3 by positivity)]

end Sym
end Astra
