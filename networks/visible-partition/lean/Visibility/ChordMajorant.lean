module
public import Visibility.SliceInvariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}


theorem half_gain (μ ν : Law L) {f : Msg L → ℝ} (hc : Continuous f) (hn : ∀ v, 0 ≤ f v) :
    (∫ u, f u ∂μ.toMeasure) ≤ 2*(∫ u, f u ∂(chord μ ν (1/2)).toMeasure) ∧
    (∫ u, f u ∂ν.toMeasure) ≤ 2*(∫ u, f u ∂(chord μ ν (1/2)).toMeasure) := by
  rw [chord_eval _ _ _ hc,clip_eq (by norm_num) (by norm_num)]
  have h₁ : 0 ≤ ∫ u, f u ∂μ.toMeasure := integral_nonneg hn
  have h₂ : 0 ≤ ∫ u, f u ∂ν.toMeasure := integral_nonneg hn
  constructor <;> linarith only [h₁,h₂]

theorem first_cont {F : Children L (k+1) → ℝ} (hc : Continuous F) (μ : Law L) :
    Continuous (fun v : Children L k =>
      ∫ u, F (insertChild (0 : Fin (k+1)) u v) ∂μ.toMeasure) := by
  let G : C(Children L k × Msg L,ℝ) :=
    ⟨fun p => F (insertChild 0 p.2 p.1),by
      apply hc.comp
      apply continuous_pi
      intro i
      refine Fin.succAboveCases (0 : Fin (k+1)) ?_ (fun j => ?_) i
      · simp only [insertChild,Fin.insertNth_apply_same]
        exact continuous_snd
      · simp only [insertChild,Fin.insertNth_apply_succAbove]
        exact (continuous_apply j).comp continuous_fst⟩
  exact (action μ).continuous.comp G.curry.continuous

theorem first_out (μ : Law L) {F : Children L (k+1) → ℝ} (hf : Continuous F) :
    (∫ v, F v ∂draws μ (k+1)) =
      ∫ v, ∫ u, F (insertChild 0 u v) ∂μ.toMeasure ∂draws μ k :=
  separate_child (fun _ : Fin (k+1) => μ) 0 hf

theorem tensor_majorant (μ ν : Law L) {F : Children L k → ℝ}
    (hc : Continuous F) (hn : ∀ v, 0 ≤ F v) :
    (∫ v, F v ∂draws μ k) ≤ 2^k*(∫ v, F v ∂draws (chord μ ν (1/2)) k) := by
  induction k with
  | zero =>
    have he : draws μ 0 = draws (chord μ ν (1/2)) 0 := by
      unfold draws
      congr 1
      funext i
      exact Fin.elim0 i
    rw [he,pow_zero,one_mul]
  | succ k ih =>
    let ρ := chord μ ν (1/2)
    have h (v : Children L k) := (half_gain μ ν (hc.comp (slot_cont 0 v))
      (fun u => hn _)).1
    have hh := integral_mono (μ := draws μ k) (compact_int (first_cont hc μ))
      ((compact_int (first_cont hc ρ)).const_mul 2) h
    rw [integral_const_mul] at hh
    rw [first_out μ hc,first_out ρ hc,pow_succ',mul_assoc]
    apply hh.trans
    exact mul_le_mul_of_nonneg_left
      (ih (first_cont hc ρ) (fun v => integral_nonneg fun u => hn _)) zero_le_two

end Leaf
end Visibility
