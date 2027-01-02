module
public import Visibility.GroupsPaid
public import Visibility.GroupsTargets

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Statements about marks used in the exchange of marks for density. -/

universe u v

namespace SBM
variable {L C : Type u} [Fintype L] [Fintype C]

/-- Without a graph: a channel below the complete marks does not lose more
information about another channel than it loses about the label. -/
def MarksLoss (M : SBM L) : Prop :=
  ∀ ⦃T : ℝ⦄, 0 < T → ∀ a : M.Domain, M.Fixed T a.val →
    ∀ {Y Z : Type v} [Fintype Y] [Fintype Z] (W : Side L Y) (H : Side L Z), W.Below M a T →
      H.average a.val ≤ Pin.condition W.kernel H.info M.prior+
        (T*M.pair M.top a-W.average M.top.val)

/-- Finitely many convex functions control the relative entropies of all pairs
of class posteriors, relative to their squared distance. -/
def PairNet (N : SBM C) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (F : Finset C(Msg C,ℝ)) (η : ℝ), 0 < η ∧ (∀ f ∈ F, Supported f) ∧
    ∀ {I J : Type} [Fintype I] [Fintype J] (μ : FiniteLaw I) (ν : FiniteLaw J)
      (w : I → Msg C) (w' : J → Msg C),
      (∀ f ∈ F, μ.expect (fun i => f (w i)) ≤ ν.expect (fun j => f (w' j))+η) →
      ∀ u v : Msg C, μ.expect (fun i => Split.edgeKL N u v (w i)) ≤
        ν.expect (fun j => Split.edgeKL N u v (w' j))+ε*Split.gapSq u v

end SBM

namespace Route
open Marks
open scoped SBM
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]

/-- The marks of the path are below the complete ones, and lose little if their
messages are close, the store is long and the slots are thin. -/
def LittleLoss (M : SBM L) : Prop :=
  ∀ (T θ η : ℝ) (a : M.Domain), 0 < θ → 0 < η →
    ∃ (η' : ℝ) (N₀ : ℕ) (μ₀ : ℝ), 0 < η' ∧ 0 < μ₀ ∧
      ∀ A : Messages L, Under A.ν A.w a.val → M.pair M.top a-η' ≤ gain M A.ν A.w →
        ∀ S : Sizes, S.θ = θ → N₀ ≤ S.N → ∀ (μ : ℝ) (hμ : 0 < μ), μ ≤ μ₀ →
          ∀ x : ℝ, 0 ≤ x → ∀ m : ℕ, x+θ+m*μ ≤ T → T ≤ x+θ+(m+3)*μ →
            (bare M S hμ A m).Below M a (T-x) ∧
            (T-x)*M.pair M.top a-(bare M S hμ A m).average M.top.val ≤ η

/-- A law with classes `π` has finitely many messages below it that separate the
fields of the classes. -/
def Seeds (M : SBM L) (π : Grouping L C) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ a : M.Domain, M.Fixed t a.val → M.Classes π a.val →
    ∃ A : Messages L, Under A.ν A.w a.val ∧ Even M π A ∧
      ∀ c e : C, c ≠ e → ∃ z, (M.quotient π).field c (joined π (A.w z)) ≠
        (M.quotient π).field e (joined π (A.w z))

/-- Messages for increasing laws with classes `π`, each refining the previous ones
and close to its law on finitely many functions. -/
def Chains (M : SBM L) (π : Grouping L C) : Prop :=
  ∀ (K : ℕ) (t : ℕ → ℝ) (a : ℕ → M.Domain),
    (∀ i ≤ K, 0 < t i ∧ M.Fixed (t i) (a i).val ∧ M.Classes π (a i).val) →
    (∀ i < K, a i ≤ a (i+1)) → ∀ A₀ : Messages L, Under A₀.ν A₀.w (a 0).val →
    ∀ (F : Finset C(Msg L,ℝ)) (ε : ℝ), 0 < ε →
      ∃ A : ℕ → Messages L, Coarser A₀ (A 0) ∧ (∀ i < K, Coarser (A i) (A (i+1))) ∧
        ∀ i ≤ K, Under (A i).ν (A i).w (a i).val ∧ Even M π (A i) ∧
          ∀ f ∈ F, |(A i).ν.expect (fun z => f ((A i).w z))-∫ u, f u ∂(a i).val.toMeasure| ≤ ε

end Route
end Visibility
