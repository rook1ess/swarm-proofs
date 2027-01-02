module
public import Visibility.GroupsHandful
public import Visibility.GroupsGrowth

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The observations every vertex makes along the path: a store of marks that is
never used up, a number of slots with at most one mark, and a thin layer of
noisy classes. -/

namespace Route
open MarkFlow Marks Twin Split
universe u

/-- Finitely many messages with positive weights. -/
structure Messages (L : Type u) [Fintype L] where
  Z : Type
  fin : Fintype Z
  ν : FiniteLaw Z
  w : Z → Msg L
  pos : ∀ z, 0 < ν.weight z

attribute [instance] Messages.fin

variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]

/-- The messages of `A` arise from those of `B` by joining some of them. -/
def Coarser (A B : Messages L) : Prop :=
  ∃ g : B.Z → A.Z, ∀ i l, ∑ z, (B.ν.weight z*(B.w z).val l)*(open scoped Classical in
    if g z = i then 1 else 0) = A.ν.weight i*(A.w i).val l

/-- The sizes of the observations. -/
structure Sizes where
  θ : ℝ
  N : ℕ
  z : ℝ
  hθ : 0 < θ
  hz : z ∈ Set.Ioo (0:ℝ) 1

variable (M : SBM L) (π : Grouping L C) (S : Sizes) {μ : ℝ} (hμ : 0 < μ) (A : Messages L) (m : ℕ)

def store : Side L (Shown (Finset.range (S.N+1)) A.Z) :=
  handful M A.w (Finset.range (S.N+1)) A.pos S.hθ

def slot : Side L (Shown {1} A.Z) := handful M A.w {1} A.pos hμ

/-- The marks without the thin layer. -/
def bare := (store M S A).append (Side.tensor fun _ : Fin m => slot M hμ A)

/-- All observations of one vertex. -/
def bundle := (bare M S hμ A m).append (gate (Side.classNoise π) S.hz)

/-- The relative entropy of the two models, averaged over a second thin layer. -/
def spent {Y : Type*} [Fintype Y] (W : Side L Y) (z x : ℝ) (n : ℕ) : ℝ :=
  twin (W.column n).kernel (W.column n).kernel (window π z (cost (M.channel x)
    ((M.flatten π).channel x))) (M.iid n) (M.iid n)

/-- The relative entropy stays bounded as the size grows. The density is shifted
by one edge per vertex pair in total. -/
def Kept {Y : Type*} [Fintype Y] (W : Side L Y) (z x : ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], spent M π W z (x+1/n) n ≤ B

/-- The mean information of a noisy class under the canonical law. -/
def level (T : ℝ) : ℝ := (Side.classNoise π).average (M.leftLaw T).val

end Route
end Visibility
