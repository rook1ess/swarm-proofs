module
public import Visibility.RateUpper
public import Visibility.PathStability
public import Visibility.GatedChannel
public import Visibility.SegmentPath
public import Visibility.BalancedNoisy

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

universe u v

/-! Statements used by the comparison of a network with its visible quotient. -/

namespace Side
open scoped SBM
variable {L C : Type u} [Fintype L] [Fintype C] {Y : Type v} [Fintype Y]

/-- The channel only depends on the class of the label. -/
def Coarse (π : Grouping L C) (W : Side L Y) : Prop :=
  ∀ a b, π.val a = π.val b → W.kernel a = W.kernel b

/-- The likelihoods of two labels are comparable. -/
def Ratio (W : Side L Y) (D : ℝ) : Prop :=
  ∀ a b y, (W.kernel a).weight y ≤ D*(W.kernel b).weight y

/-- A noisy copy of the class of the label. -/
def classNoise [Nonempty C] [DecidableEq C] (π : Grouping L C) : Side L C where
  kernel a := (MarkFlow.noisy : Side C C).kernel (π.val a)
  base := (MarkFlow.noisy : Side C C).base
  positive _ _ := (MarkFlow.noisy : Side C C).positive _ _
  full := (MarkFlow.noisy : Side C C).full

/-- Above its largest value over the steady laws of maximal potential, a convex
functional of the empirical posterior law has an exponentially small chance. -/
def ConvexTail [DecidableEq L] (W : Side L Y) (M : SBM L) : Prop :=
  ∀ ⦃t : ℝ⦄ (ht : 0 < t) (f : C(Msg L,ℝ)), Supported f → ∀ b : ℝ,
    (∀ x : M.Domain, W.Steady M ht.le x →
      (∀ y : M.Domain, W.Steady M ht.le y → W.potential M t y.val ≤ W.potential M t x.val) →
      Visibility.Star.eval f x.val < b) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      W.fullEval M (n := n) t (hit fun P => b ≤ Visibility.Star.eval f (SBM.emp P)) ≤
        Real.exp (-(c*n))

end Side

namespace SBM
open MarkFlow
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C]
  [Nonempty L] [Nonempty C]

/-- Mean square, per vertex, of the posterior mean of the hidden part of the kernel. -/
def hiddenPower (M : SBM L) (π : Grouping L C) {Y : Type v} [Fintype Y] (W : Side L Y)
    (t : ℝ) (n : ℕ) : ℝ :=
  W.fullEval M (n := n) t fun P => 1/(n:ℝ)*∑ e : Edge n,
    (P.expect fun l => M.difference (M.flatten π) (l e.val.1) (l e.val.2))^2

/-- Three independent thin layers of noisy classes and one of noisy labels. -/
def tested {Y : Type v} [Fintype Y] (π : Grouping L C) (W : Side L Y) {u w : ℝ}
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1) :=
  (((W.append (gate (Side.classNoise π) hu)).append (gate (Side.classNoise π) hu)).append
    (gate (Side.classNoise π) hu)).append (gate noisy hw)

/-- If the empirical posterior law stays below the law `a`, tested on finitely
many convex functions, and its information about the classes is not smaller in
the mean, then the hidden part has bounded total mean square. All constants are
uniform over the coarse channels and the densities up to `s`. -/
def HiddenBound (M : SBM L) (π : Grouping L C) (a : M.Domain) (s : ℝ) : Prop :=
  ∃ (R : ℕ) (f : Fin R → C(Msg L,ℝ)) (ε : ℝ), (∀ r, Supported (f r)) ∧ 0 < ε ∧
    ∀ (u w : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1) (K D : ℝ),
      ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc (0:ℝ) s,
        ∀ {Y : Type v} [Fintype Y] (W : Side L Y), W.Coarse π → W.Ratio D →
          (Side.classNoise π).average a.val-ε ≤
            W.fullEval M (n := n) t (fun P => (Side.classNoise π).average (emp P)) →
          (∀ r, (tested π W hu hw).fullEval M (n := n) t (hit fun P =>
            Visibility.Star.eval (f r) a.val+ε ≤ Visibility.Star.eval (f r) (emp P)) ≤ K/n) →
          M.hiddenPower π W t n ≤ B

/-- The remaining input for the hidden part. -/
def HiddenGoal (M : SBM L) (π : Grouping L C) : Prop :=
  ∀ (T s : ℝ) (a : M.Domain), 0 < T → s < T → M.Fixed T a.val →
    M.Classes π a.val → Walk.Bounded M T a.val → HiddenBound.{u,v} M π a s

/-- Mean square displacement of the one point posteriors. -/
def moved {n : ℕ} (P Q : FiniteLaw (Labels n L)) : ℝ :=
  (∑ i, ∑ l, ((P.expect fun x => if x i = l then 1 else 0) -
    Q.expect fun x => if x i = l then 1 else 0)^2)/n

/-- Stability of the one point posteriors when a second thin layer of noisy
labels is added. The thickness of the first layer is taken from a finite set,
and the same one serves all networks with almost the same relative entropy. -/
def StableLayers (M : SBM L) : Prop :=
  ∀ T D ε w : ℝ, 0 < T → 1 ≤ D → 0 < ε → w ∈ Set.Ioo (0:ℝ) 1 →
    ∃ (Z : Finset ℝ) (h c : ℝ), (∀ z ∈ Z, z ∈ Set.Ioo 0 w) ∧ 0 < h ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t₀ ∈ Set.Ioc 0 T,
        ∀ {Y₀ : Type v} [Fintype Y₀] (W₀ : Side L Y₀), W₀.Ratio D →
          ∃ z ∈ Z, ∀ t ∈ Set.Ioc 0 T, ∀ {Y : Type v} [Fintype Y] (W : Side L Y), W.Ratio D →
            (∀ v (hv : v ∈ Set.Ioo (0:ℝ) 1), v ≤ w →
              |(W.append (gate noisy hv)).graphPrice M t (M.iid n) -
                (W₀.append (gate noisy hv)).graphPrice M t₀ (M.iid n)| ≤ h*n) →
            ∀ u (hu : u ∈ Set.Ioo (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1), u ≤ z →
              (W.append (gate noisy hz)).fullEval M (n := n) t (fun P =>
                Pin.condition ((gate noisy hu).column n).kernel
                  (hit fun Q => ε < moved P Q) P) ≤ Real.exp (-(c*n))

end SBM
end Visibility
