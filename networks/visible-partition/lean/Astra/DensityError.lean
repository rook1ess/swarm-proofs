module

public import Astra.DensityValue
public import Astra.DensityLimit

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}

def scaledF (τ : ℝ) := S.F (τ/S.r^2)

theorem scaled_increment (ht : 0 ≤ t) (hu : t ≤ u) :
    S.scaledF u - S.scaledF t ≤ (u-t)*qreal L^2 := by
  have hp := pow_pos S.hr.1 2
  have he := div_le_div_of_nonneg_right hu hp.le
  have hg := S.F_increment (div_nonneg ht hp.le) he
  apply hg.trans
  exact (mul_le_mul_of_nonneg_left S.scale_slope (sub_nonneg.mpr he)).trans_eq (by
    rw [← sub_div,← mul_assoc,div_mul_cancel₀ _ hp.ne'])

theorem scaled_range (ht : 0 ≤ t) : S.scaledF t ∈ Set.Icc 0 (t*qreal L^2) := by
  have hu : S.scaledF 0 ≤ 0 := by
    rw [scaledF,zero_div]
    exact (S.F_mono le_rfl S.threshold_pos.le).trans_eq S.at_threshold
  have hh := S.scaled_increment le_rfl ht
  exact ⟨S.F_nonneg (div_nonneg ht (sq_nonneg _)),by linarith⟩

theorem dense_cap (ht : 0 < t) : denseValue L t ≤ 2*t*qreal L^2 := by
  obtain ⟨T,hh,hl⟩ := small_reference (L := L)
  have hp : 0 < T.lowerFactor := by linarith
  have hv := T.dense_value_upper ht hh hp
  rw [← div_div] at hv
  apply hv.trans
  apply (T.scaled_range (div_nonneg ht.le hp.le)).2.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left hl ht.le]

theorem scaled_below (ht : 0 < t) (hs : S.r ≤ 1/2) :
    S.scaledF t - denseValue L t ≤ 8*S.r*t*qreal L^3 := by
  have hq := qpos L
  have hr := S.hr.1
  have hl := S.dense_value_lower ht hs
  rw [← div_div] at hl
  have hv : t/S.upperFactor ≤ t := div_le_self ht.le (by
    unfold upperFactor; linarith [mul_pos hr hq])
  have hd := S.scaled_increment (div_nonneg ht.le S.upperFactor_pos.le) hv
  apply (sub_le_sub_left hl _).trans
  apply hd.trans
  have he := div_mul_cancel₀ t S.upperFactor_pos.ne'
  have hh := mul_le_mul_of_nonneg_right hv (show 0 ≤ 8*S.r*qreal L by positivity)
  have hb : t-t/S.upperFactor ≤ 8*S.r*qreal L*t := by
    unfold upperFactor at *
    linarith only [he,hh]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (qreal L))]

theorem scaled_above (ht : 0 < t) (hs : S.r ≤ 1/2) :
    denseValue L t - S.scaledF t ≤ 32*S.r*t*qreal L^3 := by
  have hq := qpos L
  have hr := S.hr.1
  by_cases hh : 1/2 ≤ S.lowerFactor
  · have hp : 0 < S.lowerFactor := by linarith
    have hu := S.dense_value_upper ht hs hp
    rw [← div_div] at hu
    have hv : t ≤ t/S.lowerFactor := by
      rw [le_div_iff₀ hp]
      unfold lowerFactor
      linarith only [mul_pos ht (mul_pos hr hq)]
    apply (sub_le_sub_right hu _).trans
    apply (S.scaled_increment ht.le hv).trans
    have hd : t/S.lowerFactor-t ≤ 32*S.r*t*qreal L := by
      have he := div_mul_cancel₀ t hp.ne'
      have ha := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hv)
      have hb := mul_pos ht (mul_pos hr hq)
      unfold lowerFactor at *
      linarith only [ha,he,hb]
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (qreal L))]
  have hl := (S.scaled_range ht.le).1
  have hg := dense_cap (L := L) ht
  unfold lowerFactor at hh
  linarith only [hg,hl,mul_le_mul_of_nonneg_right (le_of_not_ge hh)
    (mul_nonneg ht.le (sq_nonneg (qreal L)))]

theorem scaled_error (ht : 0 < t) (hs : S.r ≤ 1/2) :
    |S.F (t/S.r^2) - denseValue L t| ≤ 32*S.r*t*qreal L^3 := by
  have hl := S.scaled_below ht hs
  have hu := S.scaled_above ht hs
  have hpos := mul_pos (mul_pos S.hr.1 ht) (pow_pos (qpos L) 3)
  change |S.scaledF t - denseValue L t| ≤ _
  exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hl,hpos]⟩

end Astra.Sym
