module

public import Astra.DensityError

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}

theorem base_at_zero : S.F 0 = 0 := by
  have h := S.F_mono (show (0:ℝ) ≤ 0 from le_rfl) S.threshold_pos.le
  rw [S.at_threshold] at h
  exact le_antisymm h (S.F_nonneg le_rfl)

theorem dense_at_zero : denseValue L 0 = 0 := by
  have he : denseOutputs L 0 = {0} := by
    ext v
    constructor
    · rintro ⟨T,h,rfl⟩
      simp [base_at_zero]
    rintro (rfl : v = 0)
    obtain ⟨T,hs,_⟩ := small_reference (L := L)
    exact ⟨T,hs,by simp [base_at_zero]⟩
  rw [denseValue,he,csSup_singleton]

theorem dense_uniform (ht : t ∈ Set.Icc (0:ℝ) R) (hs : S.r ≤ 1/2) :
    |S.F (t/S.r^2) - denseValue L t| ≤ 32*S.r*R*qreal L^3 := by
  have hq := qpos L
  have hr := S.hr.1
  rcases ht.1.eq_or_lt with he|he
  · have hR := ht.1.trans ht.2
    rw [← he,zero_div,base_at_zero,dense_at_zero,sub_zero,abs_zero]
    positivity
  exact (S.scaled_error he hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht.2 (by positivity)) (by positivity))

theorem normalized_limit {ι : Type*} {l : Filter ι} {X : ι → Sym L}
    (hq : 5 ≤ Fintype.card L) (h : Tendsto (fun i => (X i).r) l (𝓝 0)) :
    Tendsto (fun i => (X i).normalized) l (𝓝 (denseConstant L)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hv := h.const_mul (8*qreal L)
  rw [mul_zero] at hv
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    hv.eventually_lt_const hε] with i hi hi'
  rw [Real.dist_eq]
  exact ((X i).dense_approx hq hi).trans_lt hi'

end Astra.Sym
