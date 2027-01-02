module
public import Visibility.CodeTail
public import Visibility.CodePoint

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoFinest
universe u
variable {C L : Type u} [Fintype C] [Fintype L] {Y : Type*} [MetricSpace Y]
    {M : Code → SBM L} {Q : SBM C} {T : Parameter.{u} Y} {ε : ℝ}

/-- Sufficient inputs to the nonexistence argument. A different integer
statistic is permitted for each preassigned point. -/
theorem metric_reduction (hc : Continuous M) (hd : Function.Injective Q.degree)
    (hε : 0 < ε) (h : MixedBound (fun θ => observe (M θ) 1) (observe Q 1) ε)
    (ha : ∀ θ, ∃ A : Test, Settles Q A ∧ Negative (observe Q 1) A ∧
      Positive (observe (M θ) 1) A) (ht : Estimable T) : ¬ DeterminesIntegers T := by
  apply no_finest_of_family hc hε (mixed_obstruction h) _ ht
  intro θ
  obtain ⟨A,hs,hn,hp⟩ := ha θ
  exact separates_bit (Q.distinct_matches hd) hs hn hp

variable {P : Code → GraphLaw} {R : GraphLaw} {J : Code → GraphLaw} {B b : ℝ}

theorem mixed_of_controls (hB : 0 ≤ B) (hb : 0 < b)
    (h : ∀ᶠ n in atTop, ∃ (f : Code → Graph n → ℝ) (D : ℝ),
      (∀ x, dot (R n) (f x) (f x) ≤ D) ∧
      (∀ x y k, diverge x y k → dot (R n) (f x) (f y) ≤ B*9^k) ∧
      (∀ x, Controls (P x n) (J x n) b) ∧
      ∀ x (A : Graph n → Prop), prob (J x n) A ≤ dot (R n) (f x) (hit A) + 1/4) :
    MixedBound P R (1/(4*b)) := by
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨f,D,hd,hc,ht,ha⟩ := hn
  refine ⟨f,D,hd,hc,fun x A he => ?_⟩
  have hm : prob (J x n) (fun g => ¬ A g)^2 ≤ b*prob (P x n) (fun g => ¬ A g) :=
    ht x _ (hit_mem _)
  rw [prob_compl,prob_compl] at hm
  have he' : 1-prob (P x n) A ≤ 1/(4*b) := by linarith
  have hh := (le_div_iff₀ (by positivity : 0 < 4*b)).mp he'
  nlinarith [ha x A]

end NoFinest
end Visibility
