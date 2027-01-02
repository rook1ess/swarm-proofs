module

public import Astra.Telescoping

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter

variable {L : Type*} [Fintype L]

def separation (μ : Law L) (a b : L) := ∫ u, |u.val a-u.val b| ∂μ.toMeasure

theorem sep_nonneg (μ : Law L) (a b : L) : 0 ≤ separation μ a b :=
  integral_nonneg fun _ => abs_nonneg _

theorem eq_trivial_of_sep [Nonempty L] {μ : Law L} (h : ∀ a b, separation μ a b = 0) :
    μ = trivialLaw L := by
  have hab (a b : L) : ∀ᵐ u ∂μ.toMeasure, u.val a = u.val b := by
    have hi := compact_int (μ := μ.toMeasure) (((coord_cont a).sub (coord_cont b)).abs)
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun u => abs_nonneg _) hi).mp (h a b)
    filter_upwards [he] with u hu
    exact sub_eq_zero.mp (abs_eq_zero.mp hu)
  have hall : ∀ᵐ u ∂μ.toMeasure, ∀ a b, u.val a = u.val b :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => hab a b
  have he : (id : Msg L → Msg L) =ᵐ[μ.toMeasure] (fun _ => origin L) := by
    filter_upwards [hall] with u hu
    apply Subtype.ext
    funext a
    have hs := u.property.2
    rw [Finset.sum_congr rfl (fun b _ => hu b a), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hs
    change u.val a = (qreal L)⁻¹
    exact mul_left_cancel₀ (qpos L).ne' (hs.trans (mul_inv_cancel₀ (qpos L).ne').symm)
  apply ProbabilityMeasure.toMeasure_injective
  have hm := Measure.map_congr (mβ := inferInstance) he
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hm
  exact hm

namespace Sym
variable (S : Sym L) [Nonempty L] {μ : Law L} {t : ℝ}

theorem branch_diff (hm : Centered μ) (k : ℕ) (a b : L) :
    (∫ v, S.norm v * |(S.root v).val a - (S.root v).val b| ∂draws μ k) ≤
      (k : ℝ) * (S.r * separation μ a b) := by
  have he (v : Children L k) :
      S.norm v * |(S.root v).val a - (S.root v).val b| =
        |S.branch a v - S.branch b v| / qreal L := by
    rw [← abs_of_pos (S.norm_pos v), ← abs_mul, mul_sub, root_weight, root_weight, ← sub_div,
      abs_div, abs_of_pos (qpos L)]
  simp only [he, integral_div]
  have hi := product_l1 (S.row_cont a) (S.row_cont b)
    (S.row_pos a) (S.row_pos b) (S.row_mean hm a) (S.row_mean hm b) k
  have hd (u : Msg L) : |S.row a u - S.row b u| = S.r*qreal L * |u.val a-u.val b| := by
    have hx : S.row a u - S.row b u = (S.r*qreal L)*(u.val a - u.val b) := by
      unfold row; ring
    rw [hx, abs_mul, abs_of_pos (mul_pos S.hr.1 (qpos L))]
  simp only [hd, integral_const_mul] at hi
  rw [div_le_iff₀ (qpos L)]
  apply hi.trans_eq
  unfold separation
  ring

theorem bp_contraction (ht : 0 ≤ t) (hm : Centered μ) (a b : L) :
    separation (S.bpLaw ht hm) a b ≤ t*S.r * separation μ a b := by
  let f := fun k => ∫ v, S.norm v * |(S.root v).val a - (S.root v).val b| ∂draws μ k
  let d := S.r * separation μ a b
  have hu (k : ℕ) : pois t k * f k ≤ pois t k * (k : ℝ) * d := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.branch_diff hm k a b) (pois_nonneg ht k)
  have hl (k : ℕ) : 0 ≤ pois t k * f k := mul_nonneg (pois_nonneg ht k)
    (integral_nonneg fun v => mul_nonneg (S.norm_pos v).le (abs_nonneg _))
  have hs := (pois_mean t).mul_right d
  change (∫ u, |u.val a-u.val b| ∂S.BP t μ) ≤ _
  rw [S.bp_int ht hm (f := fun u => |u.val a-u.val b|) ((coord_cont a).sub (coord_cont b)).abs]
  apply (Summable.tsum_le_tsum hu (Summable.of_nonneg_of_le hl hu hs.summable)
    hs.summable).trans_eq
  rw [hs.tsum_eq, mul_assoc]

theorem unique_subcritical (ht : 0 ≤ t) (hs : t*S.r < 1) (hf : S.Fixed t μ) :
    μ = trivialLaw L := by
  have he : S.bpLaw ht hf.1 = μ := ProbabilityMeasure.toMeasure_injective hf.2
  apply eq_trivial_of_sep
  intro a b
  have h := S.bp_contraction ht hf.1 a b
  rw [he] at h
  exact le_antisymm (by nlinarith [sep_nonneg μ a b]) (sep_nonneg μ a b)

theorem zero_subcritical (ht : 0 ≤ t) (hs : t*S.r < 1) : S.F t = 0 := by
  have he : S.values t = {0} := by
    ext z
    constructor
    · rintro ⟨μ,hf,rfl⟩
      rw [S.unique_subcritical ht hs hf]
      exact S.potential_trivial t
    · rintro (rfl : z = 0)
      exact S.zero_mem ht
  rw [F,he,csSup_singleton]

theorem threshold_lower (h : S.positiveSet.Nonempty) : S.r⁻¹ ≤ S.threshold := by
  apply le_csInf h
  intro t ht
  rw [inv_eq_one_div, div_le_iff₀ S.hr.1]
  exact le_of_not_gt fun hlt => ht.2.ne' (S.zero_subcritical ht.1.le hlt)

end Sym
end Astra
