module
public import Visibility.AnalyticLog
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MonoRay
open MeasureTheory Real
variable {I : Type*} [Fintype I] {a x : I → ℝ} {s ε : ℝ} {S : Finset ℕ} {p : ℕ → ℝ}

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  (D : C(X,ℝ) →L[ℝ] ℝ) {F G : ℝ → C(X,ℝ)}


theorem zero_from_tail {f g : ℝ → ℝ} (ha : ∀ t, AnalyticAt ℝ g t)
    (hd : ∀ t, HasDerivAt f (g t) t) {u : ℝ} (hz : ∀ s, u ≤ s → f s = 0) :
    ∀ s, f s = 0 := by
  have he : ∀ t, u < t → g t = 0 := by
    intro t ht
    have h : f =ᶠ[𝓝 t] (fun _ => 0) :=
      (lt_mem_nhds ht).mono fun s hs => hz s (le_of_lt hs)
    exact (hd t).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h)
  have h₀ : AnalyticOnNhd ℝ g Set.univ := fun t _ => ha t
  have h₁ : AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) Set.univ := fun _ _ => analyticAt_const
  have he' : g = fun _ => 0 := h₀.eq_of_eventuallyEq h₁ (z₀ := u+1)
    ((lt_mem_nhds (show u < u+1 by linarith)).mono (fun t ht => he t ht))
  intro s
  have hv (t : ℝ) : deriv f t = 0 := by rw [(hd t).deriv,he']
  exact (is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) hv s u).trans (hz u le_rfl)

theorem logarithm_unique (hpos : ∀ t v, 0 < F t v)
    (hf : ∀ t, AnalyticAt ℝ F t) (hg : ∀ t, AnalyticAt ℝ G t)
    (hd : ∀ t v, HasDerivAt (fun z => F z v) (G t v) t)
    {u : ℝ} (hz : ∀ s, u ≤ s → D (logValue (F s) (hpos s)) = 0) :
    ∀ s, D (logValue (F s) (hpos s)) = 0 :=
  zero_from_tail (fun t => (D.analyticAt _).comp (slope_analytic hpos hf hg t))
    (scalar_deriv D hpos hf hg hd) hz

end MonoRay
end Visibility
