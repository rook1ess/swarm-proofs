module
public import Visibility.RateNoChain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The only statement about the tests that the last step of the bound on the hidden
part uses. It does not mention the recursion.
-/
namespace Inside
open MeasureTheory SBM MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype C] [DecidableEq C]
  [Nonempty C]

/-- The class part of the law is close to `a` on the tests `G`, and its hidden
part is small. -/
def Near (M : SBM L) (π : Grouping L C) (a : Law L) (G : Finset C(Msg L,ℝ)) (η : ℝ)
    (μ : Law L) : Prop :=
  (∀ g ∈ G, |∫ u, g (blur M π u) ∂μ.toMeasure-∫ u, g u ∂a.toMeasure| ≤ η) ∧ inner₂ M π μ ≤ η

/-- Suitable convex tests, as in `HiddenBound`, force the empirical law of every
network with one layer of noisy classes and one of noisy labels to be near the
limit law, except with probability of order one over `n`. -/
def NearLimit (M : SBM L) (π : Grouping L C) (a : Law L) (s : ℝ) : Prop :=
  ∀ (G : Finset C(Msg L,ℝ)) (η : ℝ), 0 < η →
  ∃ (R : ℕ) (f : Fin R → C(Msg L,ℝ)) (ε : ℝ), (∀ r, Supported (f r)) ∧ 0 < ε ∧
    ∀ (u w : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1) (K D : ℝ),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc (0:ℝ) s,
        ∀ {Y : Type v} [Fintype Y] (W : Side L Y), W.Ratio D →
          (Side.classNoise π).average a-ε ≤
            W.fullEval M (n := n) t (fun P => (Side.classNoise π).average (emp P)) →
          (∀ r, (tested π W hu hw).fullEval M (n := n) t (hit fun P =>
            Visibility.Star.eval (f r) a+ε ≤ Visibility.Star.eval (f r) (emp P)) ≤ K/n) →
          ∀ (z δ : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) (hδ : δ ∈ Set.Ioo (0:ℝ) 1),
            u/2 ≤ z → z ≤ u → δ ≤ w →
            ((W.append (gate (Side.classNoise π) hz)).append (gate noisy hδ)).fullEval M
              (n := n) t (hit fun P => ¬Near M π a G η (emp P)) ≤ B/n

end Inside

/-!
Wanted: `Inside.near_limit (hp : M.HasPrior a) (ha : Inside.Classy M π a) (s : ℝ) :
Inside.NearLimit M π a s`.
-/
end Visibility
