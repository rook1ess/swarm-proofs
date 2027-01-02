module
public import Visibility.SmoothingWidth

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable {Z : Type*} [Fintype Z] (H : Side L Z) {s z U : ℝ}

variable {r : ℝ} (hd : 0 < d) (hb : d < b) (hr : 1 < r)
  (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)

open Visibility.Star
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {m : X → Law L}

variable {x : X → M.Domain} {q : X → ℝ}


variable {a h v D : ℝ} (p : WeakFamily P (fun i => (x i).val))

def smoothLoss (ht : 0 ≤ t) (hd : 0 < d) (b r : ℝ)
    (x : X → M.Domain) (q : X → ℝ) (p : WeakFamily P (fun i => (x i).val))
    (a h : ℝ) :=
  combinedLoss M W H ht hd b r x (level a h q) p + h^2 +
    defect M W H ht hd b r (posteriorMean M p) a ^ 2

theorem dispersion_nonneg : 0 ≤ dispersion p hd b r :=
  integral_nonneg fun _ => sq_nonneg _

theorem cost_lower (ht : 0 ≤ t) (q : X → ℝ) :
    secondSpread P q + defect M W H ht hd b r (posteriorMean M p) (∫ i, q i ∂P) ^ 2 ≤
      combinedLoss M W H ht hd b r x q p := by
  unfold combinedLoss
  have he := dispersion_nonneg M hd (b := b) (r := r) p
  linarith only [he,spread_nonneg P (fun i => H.average (x i).val)]

include hb hr in
theorem center_correction (ht : 0 ≤ t) (hi : Integrable q P)
    (hv : 0 < v) (hv' : v ≤ secondSpread P q) (he : (∫ i, q i ∂P)^2 ≤ D)
    (ha : a ∈ Set.Icc 0 U) (hu : ∀ i, level a h q i ∈ Set.Icc 0 U) :
    smoothLoss M W H ht hd b r x q p a h ≤
      widthCost v D (3*exp U*b) * combinedLoss M W H ht hd b r x (level a h q) p := by
  have hz := integral_range (level_integrable hi a h) hu
  have hl := cost_lower M W H hd (b := b) (r := r) p ht (level a h q)
  have h₁ := (spread_lower hi hv' a h).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans hl)
  have h₂ := (le_add_of_nonneg_left (spread_nonneg P (level a h q))).trans hl
  exact width_scalar hv ((sq_nonneg _).trans he)
    (defect_positive M W H hd hb hr ht _ _) h₁ h₂ (mean_shift hi he a h)
    (defect_shift M W H hd hb hr ht _ ha hz)

end Ordered
end Visibility
