module
public import Visibility.EntropyLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Pin

/-- A finite menu of rewards and a nondecreasing score for their empirical average. -/
structure Menu (L A : Type*) where
  reward : A → L → ℝ
  utility : ℝ → ℝ
  mono : Monotone utility
  lip : ∀ x y, |utility x - utility y| ≤ |x-y|

namespace Menu
variable {L A : Type*} [Fintype L] [Fintype A] [Nonempty A] (D : Menu L A)
    {n : ℕ} [NeZero n]

def best (u : Msg L) := Finset.univ.sup' Finset.univ_nonempty
  (fun a => linearTest (D.reward a) u)

theorem best_eq (u : Msg L) : ∃ a, D.best u = linearTest (D.reward a) u := by
  obtain ⟨a,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => linearTest (D.reward a) u)
  exact ⟨a,h⟩

theorem best_le (a : A) (u : Msg L) : linearTest (D.reward a) u ≤ D.best u :=
  Finset.le_sup' (fun i => linearTest (D.reward i) u) (Finset.mem_univ a)

theorem best_cont : Continuous D.best := by
  have h := Continuous.finset_sup' (f := fun a => linearTest (D.reward a))
    Finset.univ_nonempty (fun a _ => linear_cont (D.reward a))
  have he : D.best = Finset.univ.sup' Finset.univ_nonempty (fun a => linearTest (D.reward a)) := by
    funext u; rw [Finset.sup'_apply]; rfl
  rwa [he]

theorem best_supported : Supported D.best := by
  refine ⟨D.best_cont,fun u => ?_⟩
  obtain ⟨a,ha⟩ := D.best_eq u
  exact ⟨D.reward a,ha.symm,D.best_le a⟩

def test (μ : Law L) := D.utility (∫ u, D.best u ∂μ.toMeasure)

theorem test_cont : Continuous D.test := by
  have h : Continuous D.utility := by
    apply Metric.continuous_iff.mpr
    intro x ε hε
    refine ⟨ε,hε,fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    exact (D.lip y x).trans_lt hy
  exact h.comp (law_cont D.best_cont)

def avg (a : Fin n → A) (x : Labels n L) :=
  (uniform (Fin n)).expect (fun i => D.reward (a i) (x i))

def gain (a : Fin n → A) (x : Labels n L) := D.utility (D.avg a x)

def value (P : FiniteLaw (Labels n L)) := Finset.univ.sup' Finset.univ_nonempty
  (fun a => P.expect (D.gain a))

theorem optimal (P : FiniteLaw (Labels n L)) : ∃ a, D.value P = P.expect (D.gain a) := by
  obtain ⟨a,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => P.expect (D.gain a))
  exact ⟨a,h⟩

theorem payoff_le (P : FiniteLaw (Labels n L)) (a : Fin n → A) :
    P.expect (D.gain a) ≤ D.value P :=
  Finset.le_sup' (fun i => P.expect (D.gain i)) (Finset.mem_univ a)

theorem refines {Y : Type*} [Fintype Y] (K : Labels n L → FiniteLaw Y) (P : FiniteLaw (Labels n L)) :
    D.value P ≤ condition K D.value P := by
  obtain ⟨a,h⟩ := D.optimal P
  rw [h,← replica_marginal P K]
  exact expect_mono _ fun _ => D.payoff_le _ _

omit [Nonempty A] in
theorem coefficients : ∃ B : ℝ, 0 < B ∧ ∀ a i, |D.reward a i| ≤ B := by
  obtain ⟨B,hB,h⟩ := bounded (fun z : A × L => D.reward z.1 z.2)
  exact ⟨B,hB,fun a i => h (a,i)⟩

theorem value_bound {B : ℝ} (h : ∀ a i, |D.reward a i| ≤ B)
    (P : FiniteLaw (Labels n L)) : |D.value P| ≤ B + |D.utility 0| := by
  obtain ⟨a,ha⟩ := D.optimal P
  rw [ha]
  apply abs_expect_le
  intro x
  have hu := D.lip (D.avg a x) 0
  rw [sub_zero] at hu
  have hv : |D.avg a x| ≤ B := abs_expect_le _ fun _ => h _ _
  unfold gain
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1,neg_le_abs (D.utility 0)],
    by linarith [(abs_le.mp hu).2,le_abs_self (D.utility 0)]⟩

end Menu
end Visibility
