module
public import Visibility.MixingPower

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable {μ ν : Law L}

def splice (μ ν : Law L) (S : Finset (Fin k)) (j : Fin k) := if j ∈ S then μ else ν

theorem replace_draw (μ ν : Law L) {F : Children L (k+1) → ℝ} (hf : Continuous F)
    {B : ℝ} (i : Fin (k+1))
    (hi : ∀ v : Children L k,
      |(∫ u, F (insertChild i u v) ∂μ.toMeasure) -
        ∫ u, F (insertChild i u v) ∂ν.toMeasure| ≤ B)
    (S : Finset (Fin (k+1))) (hS : i ∉ S) :
    |(∫ v, F v ∂independent (splice μ ν (insert i S))) -
      ∫ v, F v ∂independent (splice μ ν S)| ≤ B := by
  let m := splice μ ν (insert i S)
  let l := splice μ ν S
  have hm : m i = μ := by simp [m,splice]
  have hl : l i = ν := by simp [l,splice,hS]
  have he : m ∘ i.succAbove = l ∘ i.succAbove := by
    funext j
    simp [m,l,splice,Fin.succAbove_ne]
  have h₁ := coor_int m i hf
  have h₂ := coor_int l i hf
  rw [he,hm] at h₁
  rw [hl] at h₂
  rw [separate_child m i hf,separate_child l i hf,he,hm,hl,← integral_sub h₁ h₂,
    ← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := independent (l ∘ i.succAbove))
      (f := fun v => (∫ u, F (insertChild i u v) ∂μ.toMeasure) -
        ∫ u, F (insertChild i u v) ∂ν.toMeasure) (Eventually.of_forall hi)

theorem replace_all (μ ν : Law L) {F : Children L (k+1) → ℝ} (hf : Continuous F)
    {B : ℝ} (hi : ∀ (i : Fin (k+1)) (v : Children L k),
      |(∫ u, F (insertChild i u v) ∂μ.toMeasure) -
        ∫ u, F (insertChild i u v) ∂ν.toMeasure| ≤ B) :
    |(∫ v, F v ∂draws μ (k+1)) - ∫ v, F v ∂draws ν (k+1)| ≤ (k+1:ℝ)*B := by
  let G := fun S => ∫ v, F v ∂independent (splice μ ν S)
  have h (S : Finset (Fin (k+1))) : |G S-G ∅| ≤ S.card*B := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hS ih =>
      apply (abs_sub_le _ (G S) _).trans
      rw [Finset.card_insert_of_notMem hS,Nat.cast_succ,add_mul,one_mul,add_comm (_*_)]
      exact add_le_add (replace_draw μ ν hf i (hi i) S hS) ih
  have e₁ : splice μ ν (Finset.univ : Finset (Fin (k+1))) = fun _ => μ := by
    funext j;simp [splice]
  have e₂ : splice μ ν (∅ : Finset (Fin (k+1))) = fun _ => ν := by
    funext j;simp [splice]
  have hh := h Finset.univ
  simp only [G,e₁,e₂,Finset.card_univ,Fintype.card_fin,Nat.cast_succ] at hh
  exact hh

end ReplicaMetric
end Visibility
