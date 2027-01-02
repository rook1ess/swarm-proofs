module
public import Visibility.LogMatch

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)

variable {K : M.Domain → M.Domain} {V : M.Domain → ℝ} {x y : M.Domain}

variable {d b : ℝ} {D : Law L} {h : L → ℝ}

variable {c e : ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (hR : Rule M t K V) (ht : 0 < t) (ho : Below d b x.val y.val)
    (he : siteValue M t V x = siteValue M t V y)

variable (hx : K x = x) (hy : K y = y) {w u v : Msg L}


variable (hB : Bridge M t b K)

include hd hw hR ht ho he hx hy hB in
theorem slot_match (hz : probeGap M x.val y.val u = 0)
    (hv : v ∈ carrier M d b K x y) (hD : D = x.val ∨ D = y.val) :
    LogMatch (meanLaw M hR.cont x y) D (productField M u v) := by
  have hh := product_open M hd hw u v
  have hh' := mul_pos hd hd
  have he' := product_zero M hd hw hR ht ho he hx hy hB hz hv
  have hl := mean_between M hd hw hR ht ho he hx hy hh' hh.close
  have hm := mean_order M hd hw hR ht ho he hx hy hh' (b*b)
  rcases hD with h|h
  · rw [h]
    exact (match_of_readout hh' hh hm.1 (hl.1.antisymm (hl.2.trans_eq he'.symm))).symm
  rw [h]
  exact match_of_readout hh' hh hm.2 (hl.2.antisymm (he'.symm.le.trans hl.1))

def intensityKL (a b : ℝ) := a * (log a - log b) - a + b

theorem intensityKL_scale {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    intensityKL (r*a) (r*b) = r * intensityKL a b := by
  rw [intensityKL,intensityKL,log_mul hr.ne' ha.ne',log_mul hr.ne' hb.ne']
  ring

theorem intensityKL_mean (hm : M.HasPrior μ)
    (h g : L → ℝ) (hp : ∀ w, 0 < linearTest h w) (hq : ∀ w, 0 < linearTest g w) :
    (∫ w, intensityKL (linearTest h w) (linearTest g w) ∂μ.toMeasure) =
      (∫ w, linearTest h w * log (linearTest h w) ∂μ.toMeasure)
      - (∫ w, linearTest h w * log (linearTest g w) ∂μ.toMeasure)
      - linearTest h M.centre + linearTest g M.centre := by
  have hc : Continuous (fun w => linearTest h w * log (linearTest h w)) :=
    (linear_cont h).mul ((linear_cont h).log fun w => (hp w).ne')
  have hd' : Continuous (fun w => linearTest h w * log (linearTest g w)) :=
    (linear_cont h).mul ((linear_cont g).log fun w => (hq w).ne')
  have h₁ := compact_int (μ := μ.toMeasure) hc
  have h₂ := compact_int (μ := μ.toMeasure) hd'
  have h₃ := compact_int (μ := μ.toMeasure) (linear_cont h)
  have h₄ : Integrable (fun w => linearTest h w * log (linearTest h w) -
      linearTest h w * log (linearTest g w)) μ.toMeasure := h₁.sub h₂
  have h₅ : Integrable (fun w => linearTest h w * log (linearTest h w) -
      linearTest h w * log (linearTest g w) - linearTest h w) μ.toMeasure := h₄.sub h₃
  simp only [intensityKL,mul_sub]
  rw [integral_add h₅ (compact_int (linear_cont g)),integral_sub h₄ h₃,
    integral_sub h₁ h₂,M.linear_mean hm,M.linear_mean hm]

theorem match_divergence (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    {g : L → ℝ} (hp : ∀ w, 0 < linearTest h w) (hq : ∀ w, 0 < linearTest g w)
    (hl : LogMatch μ ν h) (hr : LogMatch μ ν g) :
    (∫ w, intensityKL (linearTest h w) (linearTest g w) ∂μ.toMeasure) =
      ∫ w, intensityKL (linearTest h w) (linearTest g w) ∂ν.toMeasure := by
  rw [intensityKL_mean M hm h g hp hq,intensityKL_mean M hn h g hp hq,hl h,hr h]

end Leaf
end Visibility
