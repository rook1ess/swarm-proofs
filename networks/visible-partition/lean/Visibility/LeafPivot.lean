module
public import Visibility.LawChord

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

variable {F : Children L (k+1) → ℝ} {J : Children L k → ℝ}


def Pivot (μ ν : Law L) (F : Children L (k+1) → ℝ) (J : Children L k → ℝ) :=
  ∀ (i : Fin (k+1)) (v : Children L k),
    (∫ u, F (insertChild i u v) ∂ν.toMeasure) -
    (∫ u, F (insertChild i u v) ∂μ.toMeasure) = J v

theorem slot_cont (i : Fin (k+1)) (v : Children L k) :
    Continuous (fun u => insertChild i u v) := by
  apply continuous_pi
  intro j
  refine Fin.succAboveCases i ?_ (fun j => ?_) j
  · simp only [insertChild,Fin.insertNth_apply_same]
    exact continuous_id
  · simp only [insertChild,Fin.insertNth_apply_succAbove]
    exact continuous_const

def patched (μ ν : Law L) (s : ℝ) (S : Finset (Fin k)) (z : ℝ) :=
  splice (chord μ ν z) (chord μ ν s) S

theorem patched_cont (μ ν : Law L) (s : ℝ) (S : Finset (Fin k)) :
    Continuous (patched μ ν s S) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ S
  · simpa only [patched,splice,ite_eq_left h] using chord_cont μ ν
  simp only [patched,splice,ite_eq_right h]
  exact continuous_const

theorem patched_diagonal (μ ν : Law L) (s : ℝ) (S : Finset (Fin k)) :
    patched μ ν s S s = fun _ => chord μ ν s := by
  ext1 i
  simp [patched,splice]

theorem independent_cont {X : Type*} [TopologicalSpace X] {p : X → Fin k → Law L}
    (hp : Continuous p) (hc : Continuous J) :
    Continuous (fun x => ∫ v, J v ∂independent (p x)) := by
  have hv : Continuous (fun x => ProbabilityMeasure.pi (p x)) :=
    ProbabilityMeasure.continuous_pi.comp hp
  exact (law_cont hc).comp hv

theorem swap_slot (hf : Continuous F) (h : Pivot μ ν F J) (s z : ℝ)
    (i : Fin (k+1)) (S : Finset (Fin (k+1))) (hs : i ∉ S) :
    (∫ v, F v ∂independent (patched μ ν s (insert i S) z)) -
    (∫ v, F v ∂independent (patched μ ν s S z)) =
    (clip z-clip s)*(∫ v, J v ∂independent (patched μ ν s S z ∘ i.succAbove)) := by
  let p := patched μ ν s (insert i S) z
  let q := patched μ ν s S z
  have hp : p i = chord μ ν z := by simp [p,patched,splice]
  have hq : q i = chord μ ν s := by simp [q,patched,splice,hs]
  have he : p ∘ i.succAbove = q ∘ i.succAbove := by
    funext j
    simp [p,q,patched,splice,Fin.succAbove_ne]
  have h₁ := coor_int p i hf
  have h₂ := coor_int q i hf
  rw [he,hp] at h₁
  rw [hq] at h₂
  rw [separate_child p i hf,separate_child q i hf,he,hp,hq,← integral_sub h₁ h₂,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  exact (chord_step μ ν s z (hf.comp (slot_cont i v))).trans
    (congrArg ((clip z-clip s)*·) (h i v))

end Leaf
end Visibility
