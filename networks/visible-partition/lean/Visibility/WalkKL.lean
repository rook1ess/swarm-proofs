module
public import Visibility.WalkLog

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable (h : Exchange M S Z μ ν)


section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (P : Measure X) [IsProbabilityMeasure P] {f g : X → ℝ}

theorem mean_KL (hf : Continuous f) (hg : Continuous g) (hp : ∀ x, 0 < f x)
    (hq : ∀ x, 0 < g x) :
    (∫ x, intensityKL (f x) (g x) ∂P) = (∫ x, f x * log (f x) ∂P)
      - (∫ x, f x * log (g x) ∂P) - (∫ x, f x ∂P) + ∫ x, g x ∂P := by
  have ha : Continuous (fun x => f x * log (f x)) := hf.mul (hf.log fun x => (hp x).ne')
  have hb : Continuous (fun x => f x * log (g x)) := hf.mul (hg.log fun x => (hq x).ne')
  have hc : Continuous (fun x => f x * log (f x) - f x * log (g x)) := ha.sub hb
  have hd : Continuous (fun x => f x * log (f x) - f x * log (g x) - f x) := hc.sub hf
  simp only [intensityKL,mul_sub]
  rw [integral_add (compact_int hd) (compact_int hg),integral_sub (compact_int hc) (compact_int hf),
    integral_sub (compact_int ha) (compact_int hb)]

theorem mean_lambda (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    (∫ x, Λ (f x) ∂P) = (∫ x, f x * log (f x) ∂P) - (∫ x, f x ∂P) + 1 := by
  have ha : Continuous (fun x => f x * log (f x)) := hf.mul (hf.log fun x => (hp x).ne')
  have hc : Continuous (fun x => f x * log (f x) - f x) := ha.sub hf
  simp only [Λ]
  rw [integral_add (compact_int hc) (integrable_const _),integral_sub (compact_int ha) (compact_int hf),
    integral_const,probReal_univ,one_smul]

end

include h

theorem same_entropy (k : ℕ) (hu : u ∈ Z) (hv : v ∈ S) :
    (∫ w, Λ (value M w u v) ∂draws μ k) = ∫ w, Λ (value M w u v) ∂draws ν k := by
  have hp (w : Children L k) := value_pos M w u v
  rw [mean_lambda _ (value_path M u v) hp,mean_lambda _ (value_path M u v) hp,
    same_cross M h k u v hu hv,same_mass M h]

theorem same_KL (k : ℕ) {a : Msg L} (hu : u ∈ Z) (hv : v ∈ S) (ha : a ∈ S) :
    (∫ w, intensityKL (value M w u v) (value M w u a) ∂draws μ k) =
      ∫ w, intensityKL (value M w u v) (value M w u a) ∂draws ν k := by
  have hp (w : Children L k) := value_pos M w u v
  have hq (w : Children L k) := value_pos M w u a
  rw [mean_KL _ (value_path M u v) (value_path M u a) hp hq,
    mean_KL _ (value_path M u v) (value_path M u a) hp hq,
    same_cross M h k u v hu hv,same_cross M h k u v hu ha,same_mass M h,same_mass M h k u a]

end Walk
end Visibility
