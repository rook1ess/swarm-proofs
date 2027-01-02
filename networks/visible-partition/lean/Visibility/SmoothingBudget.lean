module
public import Visibility.DefectSquare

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


def secondSpread (P : Measure X) (f : X → ℝ) :=
  ∫ i, (f i-∫ j, f j ∂P)^2 ∂P

def dispersion (p : WeakFamily P m) (hd : 0 < d) (b r : ℝ) :=
  ∫ i, radius (gap (m i) p.mean) hd b r ^ 2 ∂P

omit [IsProbabilityMeasure P] in
theorem square_integral {A f : X → ℝ} (ha : Integrable A P)
    (h : ∀ i, (f i)^2 ≤ A i) :
    (∫ i, (f i)^2 ∂P) ≤ ∫ i, A i ∂P :=
  integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) ha
    (Eventually.of_forall h)

theorem average_budget (p : WeakFamily P m) {A q : X → ℝ} (ha : Integrable A P)
    (h : ∀ i, jointSquare H hd b r p.mean (m i) (∫ j, q j ∂P) (q i) ≤ A i) :
    dispersion p hd b r + secondSpread P q + secondSpread P (fun i => H.average (m i)) ≤
      3*(∫ i, A i ∂P) := by
  unfold jointSquare at h
  rw [p.charge H] at h
  have h₁ : dispersion p hd b r ≤ ∫ i, A i ∂P :=
    square_integral (f := fun i => radius (gap (m i) p.mean) hd b r) ha
      fun i => le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _))
        (sq_nonneg _)) (h i)
  have h₂ : secondSpread P q ≤ ∫ i, A i ∂P :=
    square_integral (f := fun i => q i-∫ j, q j ∂P) ha fun i =>
      le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _))
        (sq_nonneg _)) (h i)
  have h₃ : secondSpread P (fun i => H.average (m i)) ≤ ∫ i, A i ∂P :=
    square_integral (f := fun i => H.average (m i)-∫ j, H.average (m j) ∂P) ha fun i =>
      le_trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))) (h i)
  linarith only [h₁,h₂,h₃]

theorem constant_budget {A a : X → ℝ} {d K : ℝ} (ha : Integrable a P) (hA : Integrable A P)
    (h : ∀ i, d ≤ K*(a i+A i)) :
    d ≤ K*((∫ i, a i ∂P)+(∫ i, A i ∂P)) := by
  have hi : Integrable (fun i => K*(a i+A i)) P := (ha.add hA).const_mul K
  have hh := integral_mono (integrable_const d) hi (fun i => h i)
  rwa [integral_const,probReal_univ,one_smul,integral_const_mul,integral_add ha hA] at hh

theorem total_budget {x y u v g K R : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ R)
    (he : v = 12*K*(g+u)) (hx : x ≤ 3*v) (hy : y ≤ R*(u+v)) :
    x+y ≤ (36*K+R*(1+12*K))*(g+u) := by
  subst v
  linarith only [hx,hy,mul_nonneg hr hg]

def posteriorMean {x : X → M.Domain} (p : WeakFamily P (fun i => (x i).val)) : M.Domain :=
  ⟨p.mean,p.prior M (fun i => (x i).property)⟩

end Ordered
end Visibility
