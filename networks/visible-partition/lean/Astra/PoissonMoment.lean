module

public import Astra.Threshold

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter

abbrev Observable (L : Type*) [Fintype L] := (k : ℕ) → Children L k → ℝ

variable {L : Type*} [Fintype L]

/-- A certified expectation in the independent Poisson reference experiment.
    Absolute convergence is part of the assertion. -/
structure Moment (μ : Law L) (t : ℝ) (f : Observable L) (b : ℝ) : Prop where
  cont : ∀ k, Continuous (f k)
  sum : HasSum (fun k => pois t k * ∫ z, f k z ∂draws μ k) b

namespace Moment
variable {μ : Law L} {t a b : ℝ} {f g : Observable L}

theorem mono (hf : Moment μ t f a) (hg : Moment μ t g b) (ht : 0 ≤ t)
    (h : ∀ k z, f k z ≤ g k z) : a ≤ b := by
  rw [← hf.sum.tsum_eq,← hg.sum.tsum_eq]
  exact hf.sum.summable.tsum_le_tsum (fun k =>
    mul_le_mul_of_nonneg_left (integral_mono (compact_int (hf.cont k)) (compact_int (hg.cont k))
      (h k)) (pois_nonneg ht k)) hg.sum.summable

theorem congr (hf : Moment μ t f a) (h : ∀ k z, f k z = g k z) (he : a = b) :
    Moment μ t g b := by
  rw [← show f = g from funext fun k => funext (h k), ← he]
  exact hf

theorem const (μ : Law L) (t c : ℝ) : Moment μ t (fun _ _ => c) c := by
  refine ⟨fun _ => continuous_const,?_⟩
  simpa using (pois_total t).mul_right c

theorem add (hf : Moment μ t f a) (hg : Moment μ t g b) :
    Moment μ t (fun k z => f k z + g k z) (a+b) := by
  refine ⟨fun k => (hf.cont k).add (hg.cont k),?_⟩
  simp only [integral_add (compact_int (hf.cont _)) (compact_int (hg.cont _)),mul_add]
  exact hf.sum.add hg.sum

theorem sub (hf : Moment μ t f a) (hg : Moment μ t g b) :
    Moment μ t (fun k z => f k z - g k z) (a-b) := by
  refine ⟨fun k => (hf.cont k).sub (hg.cont k),?_⟩
  simp only [integral_sub (compact_int (hf.cont _)) (compact_int (hg.cont _)),mul_sub]
  exact hf.sum.sub hg.sum

theorem scale (c : ℝ) (hf : Moment μ t f a) :
    Moment μ t (fun k z => c*f k z) (c*a) := by
  refine ⟨fun k => continuous_const.mul (hf.cont k),?_⟩
  simp only [integral_const_mul,mul_left_comm (pois t _) c]
  exact hf.sum.mul_left _

theorem total {I : Type*} [Fintype I] {F : I → Observable L} {A : I → ℝ}
    (h : ∀ i, Moment μ t (F i) (A i)) :
    Moment μ t (fun k z => ∑ i, F i k z) (∑ i, A i) := by
  refine ⟨fun k => continuous_finsetSum _ (fun i _ => (h i).cont k),?_⟩
  have he (k : ℕ) : (∫ z, ∑ i, F i k z ∂draws μ k) = ∑ i, ∫ z, F i k z ∂draws μ k :=
    integral_finsetSum _ (fun i _ => compact_int ((h i).cont k))
  simp only [he, Finset.mul_sum]
  exact hasSum_sum (fun i _ => (h i).sum)

theorem product (μ : Law L) (t : ℝ) {w : Msg L → ℝ} (hw : Continuous w) :
    Moment μ t (fun _ z => ∏ i, w (z i)) (Real.exp (t*((∫ u, w u ∂μ.toMeasure)-1))) := by
  let r := ∫ u, w u ∂μ.toMeasure
  refine ⟨fun _ => continuous_finsetProd _ (fun i _ => hw.comp (continuous_apply i)),?_⟩
  have he (k : ℕ) : (∫ z, ∏ i, w (z i) ∂draws μ k) = r^k := by
    rw [draws,integral_fintype_prod_eq_pow w,Fintype.card_fin]
  simp only [he,pois]
  have hh := (NormedSpace.expSeries_div_hasSum_exp (t*r)).mul_left (Real.exp (-t))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at hh
  convert hh using 1
  · funext k
    rw [mul_pow]; ring
  · congr 1; unfold r; ring

end Moment

namespace Sym
variable [Nonempty L] (S : Sym L) {μ : Law L} {t : ℝ}

theorem norm_moment (hm : Centered μ) (t : ℝ) :
    Moment μ t (fun _ z => S.norm z) 1 := by
  refine ⟨fun _ => S.norm_cont,?_⟩
  simp only [S.norm_mean hm, mul_one]
  exact pois_total t

theorem branch_moment (hm : Centered μ) (t : ℝ) (a : L) :
    Moment μ t (fun _ z => S.branch a z) 1 := by
  refine ⟨fun _ => S.branch_cont a,?_⟩
  simp only [S.branch_mean hm, mul_one]
  exact pois_total t

theorem posterior_moment (ht : 0 ≤ t) (hm : Centered μ) {f : Msg L → ℝ} (hf : Continuous f) :
    Moment μ t (fun _ z => S.norm z * f (S.root z)) (∫ u, f u ∂S.BP t μ) :=
  ⟨fun _ => S.tested_cont hf,S.test_series ht hm hf⟩

end Sym
end Astra
