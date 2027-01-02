module
public import Visibility.GroupsHandful

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Statements used in the last step of the comparison with the visible quotient. -/

universe u v

namespace Side
open scoped SBM
variable {L : Type u} [Fintype L] {Y : Type v} [Fintype Y]

/-- The channel shows at most what `θ` independent marks with message law `a`
show, for the messages and for the relative entropy. -/
def Below (W : Side L Y) (M : SBM L) (a : M.Domain) (θ : ℝ) : Prop :=
  ∀ ⦃s : ℝ⦄ (hs : 0 ≤ s) (ht : 0 ≤ s+θ) (r : Portion) (x : M.Domain), (s+θ)*r.val = s →
    W.operator M hs x ≤ M.iterateBP ht (M.blend r a x) ∧
    W.psi M s x.val ≤ M.psi (s+θ) (M.blend r a x).val

/-- What one more layer adds to the relative entropy of the data. -/
def extra {Z : Type*} [Fintype Z] (W : Side L Y) (V : Side L Z) (M : SBM L) (t : ℝ) (n : ℕ) : ℝ :=
  (W.append V).graphPrice M t (M.iid n)-W.graphPrice M t (M.iid n)

end Side

namespace SBM
open MarkFlow
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C]
  [Nonempty L] [Nonempty C]

/-- A network whose channel is almost as good as the marks that complete it to
density `T` has only best laws close to `a`, uniformly up to density `s`. -/
def NearUnique (M : SBM L) (T : ℝ) (a : M.Domain) : Prop :=
  ∀ s < T, ∀ (f : C(Msg L,ℝ)) (ε : ℝ), 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ ⦃x : ℝ⦄ (hx : 0 < x), x ≤ s → ∀ {Y Z : Type v} [Fintype Y] [Fintype Z]
      (W : Side L Y) (E : Side L Z), W.Below M a (T-x) →
      (T-x)*M.pair M.top a-W.average M.top.val ≤ η → Tails.Thin E η →
      ∀ b : M.Domain, (W.append E).Best M hx.le b →
        |Visibility.Star.eval f b.val-Visibility.Star.eval f a.val| < ε

/-- Stability of the class posteriors under one more thin layer of noisy
classes, for every network whose information per mark is almost the same in
the layer and in a much thicker one. The tolerance does not depend on the
thickness nor on the channel. -/
def StableAt (M : SBM L) (π : Grouping L C) : Prop :=
  ∀ T ε : ℝ, 0 < T → 0 < ε → ∃ κ ρ : ℝ, 0 < κ ∧ ρ ∈ Set.Ioc (0:ℝ) (1/2) ∧
    ∀ D : ℝ, 1 ≤ D → ∀ v ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
        ∀ {Y : Type v} [Fintype Y] (W : Side L Y), W.Ratio D →
          ∀ (hv : v ∈ Set.Ioo (0:ℝ) 1) (hz : v*ρ ∈ Set.Ioo (0:ℝ) 1),
            W.extra (gate (Side.classNoise π) hv) M t n/v-
              W.extra (gate (Side.classNoise π) hz) M t n/(v*ρ) ≤ κ*n →
            ∀ u (hu : u ∈ Set.Ioo (0:ℝ) 1), u ≤ v*ρ →
              (W.append (gate (Side.classNoise π) hz)).fullEval M (n := n) t (fun P =>
                Pin.condition ((gate (Side.classNoise π) hu).column n).kernel
                  (hit fun Q => ε*n < Split.away π (Split.coarse π P) Q) P) ≤ Real.exp (-(c*n))

/-- Every maximizing law with classes `π` also maximizes in the model whose
kernel only depends on the classes. -/
def FlatMax (M : SBM L) (π : Grouping L C) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ a : M.Domain, M.Maximizes t a.val → M.Classes π a.val →
    (M.flatten π).Maximizes t a.val

/-- What a thin layer adds to the relative entropy, and the mean information
after it, in terms of the best laws. -/
def LayerGain (M : SBM L) : Prop :=
  ∀ ⦃t : ℝ⦄ (ht : 0 < t) {Y Z : Type v} [Fintype Y] [Fintype Z] (W : Side L Y) (H : Side L Z)
    (c v : ℝ) (hv : v ∈ Set.Ioo (0:ℝ) 1),
    ((∀ b : M.Domain, W.Best M ht.le b → c < H.average b.val) →
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], c*v*n ≤ W.extra (gate H hv) M t n ∧
        c ≤ (W.append (gate H hv)).fullEval M (n := n) t (fun P => H.average (emp P))) ∧
    ((∀ b : M.Domain, (W.append (gate H hv)).Best M ht.le b → H.average b.val < c) →
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], W.extra (gate H hv) M t n ≤ c*v*n)

end SBM

namespace Marks
variable {L : Type u} [Fintype L]

/-- Marks are what they are. -/
def HandfulBelow (M : SBM L) : Prop :=
  ∀ {Z : Type v} [Fintype Z] (ν : FiniteLaw Z) (w : Z → Msg L) (τ : ℝ) (K : Finset ℕ)
    (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ) (a : M.Domain),
    Under ν w a.val → (handful M w K hν hτ).Below M a τ

/-- One mark at a time loses a second order amount of information. -/
def SingleGain (M : SBM L) : Prop :=
  ∃ B : ℝ, ∀ {Z : Type v} [Fintype Z] (ν : FiniteLaw Z) (w : Z → Msg L) (τ : ℝ)
    (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ), τ ≤ 1 →
    τ*gain M ν w-B*τ^2 ≤ (handful M w {1} hν hτ).average M.top.val

/-- Showing all marks up to a large number loses little information. -/
def FullGain (M : SBM L) : Prop :=
  ∀ (τ : ℝ) (hτ : 0 < τ) (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ {Z : Type v} [Fintype Z] (ν : FiniteLaw Z) (w : Z → Msg L) (hν : ∀ z, 0 < ν.weight z),
    τ*gain M ν w-ε ≤ (handful M w (Finset.range (N+1)) hν hτ).average M.top.val

/-- A finite law below `a` can be refined to a finite law that is still below `a`
and close to it on finitely many functions. Linear relations that hold for
almost every message of `a` hold for the new messages. -/
def Refinable (a : Law L) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (μ : FiniteLaw I) (w : I → Msg L),
    (∀ i, 0 < μ.weight i) → Under μ w a → ∀ (F : Finset C(Msg L,ℝ)) (ε : ℝ), 0 < ε →
    ∃ (Z : Type) (_ : Fintype Z) (ν : FiniteLaw Z) (w' : Z → Msg L) (g : Z → I),
      (∀ z, 0 < ν.weight z) ∧ Under ν w' a ∧
      (∀ i l, ∑ z, (if g z = i then ν.weight z*(w' z).val l else 0) = μ.weight i*(w i).val l) ∧
      (∀ f ∈ F, |ν.expect (fun z => f (w' z))-∫ u, f u ∂a.toMeasure| ≤ ε) ∧
      ∀ c : L → ℝ, (∀ᵐ v ∂a.toMeasure, linearTest c v = 0) → ∀ z, linearTest c (w' z) = 0

end Marks
end Visibility
