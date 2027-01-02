module
public import Visibility.LogInterpolation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MonoRay
open MeasureTheory Real
variable {I : Type*} [Fintype I] {a x : I → ℝ} {s ε : ℝ} {S : Finset ℕ} {p : ℕ → ℝ}

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  (D : C(X,ℝ) →L[ℝ] ℝ) {F G : ℝ → C(X,ℝ)}


def logValue (A : C(X,ℝ)) (ha : ∀ v, 0 < A v) : C(X,ℝ) :=
  ⟨fun v => log (A v),A.continuous.log (fun v => (ha v).ne')⟩

def unitValue (A : C(X,ℝ)) (ha : ∀ v, 0 < A v) : C(X,ℝ)ˣ where
  val := A
  inv := ⟨fun v => (A v)⁻¹,A.continuous.inv₀ (fun v => (ha v).ne')⟩
  val_inv := by ext v; exact mul_inv_cancel₀ (ha v).ne'
  inv_val := by ext v; exact inv_mul_cancel₀ (ha v).ne'

omit [CompactSpace X] in
theorem inverse_value (A : C(X,ℝ)) (ha : ∀ v, 0 < A v) (v : X) :
    Ring.inverse A v = (A v)⁻¹ := by
  have he : Ring.inverse A = ((unitValue A ha)⁻¹ : C(X,ℝ)ˣ) := Ring.inverse_unit (unitValue A ha)
  rw [he]
  rfl

variable (hpos : ∀ t v, 0 < F t v) (hf : ∀ t, AnalyticAt ℝ F t) (hg : ∀ t, AnalyticAt ℝ G t)
  (hd : ∀ t v, HasDerivAt (fun z => F z v) (G t v) t)

def logSlope (F G : ℝ → C(X,ℝ)) (t : ℝ) := G t * Ring.inverse (F t)

include hpos hf hg in
theorem slope_analytic (t : ℝ) : AnalyticAt ℝ (logSlope F G) t := by
  have he : AnalyticAt ℝ Ring.inverse (F t) := analyticAt_inverse (unitValue _ (hpos t))
  exact (hg t).mul (he.comp (hf t))

include hf hg hd in
theorem value_deriv (t : ℝ) :
    HasDerivAt (fun s => logValue (F s) (hpos s)) (logSlope F G t) t := by
  apply ReplicaMetric.slope_continuous _ _ t (slope_analytic hpos hf hg t).continuousAt
  apply Eventually.of_forall
  intro s v
  have he := (hd s v).log (hpos s v).ne'
  rw [div_eq_mul_inv,← inverse_value _ (hpos s)] at he
  exact he

include hf hg hd in
theorem scalar_deriv (t : ℝ) :
    HasDerivAt (fun z => D (logValue (F z) (hpos z))) (D (logSlope F G t)) t :=
  D.hasFDerivAt.comp_hasDerivAt t (value_deriv hpos hf hg hd t)

end MonoRay
end Visibility
