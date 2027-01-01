module
public import Mathlib

@[expose] public section
/-!
# Least-squares ultrametric fitting within a factor of 800

Given a real number `D (i,j)` for every pair `i < j` of a finite set, we want an
ultrametric `U` that makes `∑ i < j, (U (i,j) - D (i,j))^2` small. An ultrametric
is the distance given by the merge heights of a hierarchical clustering. Finding
the best one is NP-hard.

The algorithm solves a linear program that gives every pair a probability
distribution over merge heights. It then goes through the heights from low to
high and merges two clusters whenever the average fractional distance between
them is at most `1/12`.

* `Fit.approximation`: for every exact optimum of the linear program and every
  order of legal merges, the output is an ultrametric whose squared error is at
  most 800 times that of any ultrametric.
* `Fit.treefit_min`: such an output always exists, a best ultrametric exists,
  and the factor of 800 holds between the two.

Not covered: the polynomial running time of the linear program solver, for which
the paper relies on the literature, and the paper's results for other exponents,
tree metrics, hierarchical correlation clustering and hardness.

The definitions below are copied from the development, so that this file can be
read on its own.
-/

namespace TreeTail
noncomputable section
/-- The merging threshold. -/
abbrev delta : ℝ := 1/12
end
end TreeTail

noncomputable section
namespace Fit
open Finset TreeTail

/-- A real number for every ordered pair of points. -/
abbrev Mat (ι : Type) := ι × ι → ℝ
/-- A weight for every ordered pair of points and every height. -/
abbrev Law (ι : Type) := ι × ι → ℝ → ℝ
/-- A family of clusters. Each cluster is listed in the order in which it was merged. -/
abbrev Forest (ι : Type) := Finset (List ι)
variable {ι : Type}

/-- A semimetric with values in `[0,1]`. Distinct points may be at distance zero. -/
structure Semi (x : Mat ι) : Prop where
  unit : ∀ e, 0 ≤ x e ∧ x e ≤ 1
  diag : ∀ i, x (i,i) = 0
  sym : ∀ i j, x (i,j) = x (j,i)
  tri : ∀ i j k, x (i,j) ≤ x (i,k) + x (k,j)

/-- Symmetry and the strong triangle inequality. -/
structure Strong (u : Mat ι) : Prop where
  sym : ∀ i j, u (i,j) = u (j,i)
  tri : ∀ i j k, u (i,j) ≤ max (u (i,k)) (u (k,j))

/-- An ultrametric: symmetric, nonnegative, zero on the diagonal, and satisfying the
strong triangle inequality. Distinct points may be at distance zero. -/
structure Ultra (u : Mat ι) : Prop extends Strong u where
  nn : ∀ e, 0 ≤ u e
  diag : ∀ i, u (i,i) = 0

/-- `tail L p s e` is the probability that the random height of the pair `e` exceeds `s`.
It is the fractional distance of the pair at height `s`. -/
def tail (L : Finset ℝ) (p : Law ι) (s : ℝ) : Mat ι :=
  fun e => ∑ h ∈ L, if s < h then p e h else 0

/-- The constraints of the linear program. Every pair has a probability distribution on
the heights `L`, and at every height the fractional distances form a semimetric. -/
structure Feasible (L : Finset ℝ) (p : Law ι) : Prop where
  nn : ∀ e, ∀ h ∈ L, 0 ≤ p e h
  prob : ∀ e, ∑ h ∈ L, p e h = 1
  sym : ∀ i j, ∀ h ∈ L, p (i,j) h = p (j,i) h
  semi : ∀ s ∈ L, Semi (tail L p s)

/-- The sum of `x` over all pairs between the clusters `a` and `b`. -/
def rect (a b : List ι) (x : Mat ι) :=
  (a.map fun i => (b.map fun j => x (i,j)).sum).sum

/-- The threshold `1/12` times the number of pairs between `a` and `b`. -/
def cap (a b : List ι) : ℝ := delta * a.length * b.length

/-- The points `i` and `j` lie in a common cluster of `P`. -/
def Same (P : Forest ι) (i j : ι) := ∃ a ∈ P, i ∈ a ∧ j ∈ a

variable [DecidableEq ι]

/-- Merge the clusters `a` and `b`. -/
def fuse (P : Forest ι) (a b : List ι) : Forest ι :=
  insert (a ++ b) ((P.erase a).erase b)

/-- Merging `a` and `b` is legal: they are distinct clusters of `P`, and the average of `x`
between them is at most `1/12`. -/
def Ready (x : Mat ι) (P : Forest ι) (a b : List ι) :=
  a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ rect a b x ≤ cap a b

/-- No legal merge is left. -/
def Stopped (x : Mat ι) (P : Forest ι) := ∀ a b, ¬ Ready x P a b

/-- `Stage x P Q`: some sequence of legal merges, in any order, leads from `P` to `Q`, and
no legal merge is left at `Q`. -/
inductive Stage (x : Mat ι) : Forest ι → Forest ι → Prop
  | stop {P : Forest ι} : Stopped x P → Stage x P P
  | join {P Q : Forest ι} {a b : List ι} : Ready x P a b → Stage x (fuse P a b) Q → Stage x P Q

variable [Fintype ι]
/-- Every point is a cluster of its own. -/
def singles (ι : Type) [Fintype ι] [DecidableEq ι] : Forest ι :=
  univ.image fun i => [i]

end Fit
end

noncomputable section
namespace Fit
open Finset TreeTail
variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- `Run x L f Q`: the algorithm processes the heights `L` in increasing order, starting from
single points. `f s` is the family of clusters after height `s`, and `Q` is the last one. -/
inductive Run (x : ℝ → Mat ι) : Finset ℝ → (ℝ → Forest ι) → Forest ι → Prop
  | start : Run x ∅ (fun _ => singles ι) (singles ι)
  | step {S : Finset ℝ} {s : ℝ} {g : ℝ → Forest ι} {P R : Forest ι} :
      (∀ r ∈ S, r < s) → Run x S g P → Stage (x s) P R →
      Run x (insert s S) (Function.update g s R) R

open scoped Classical in
/-- The heights at which the two points of `e` lie in a common cluster. -/
def hit (L : Finset ℝ) (f : ℝ → Forest ι) (e : ι × ι) :=
  L.filter fun s => Same (f s) e.1 e.2

/-- The first height at which the two points of `e` lie in a common cluster. -/
def first (L : Finset ℝ) (f : ℝ → Forest ι) : Mat ι := fun e =>
  if h : (hit L f e).Nonempty then (hit L f e).min' h else 0

end Fit
end

noncomputable section
namespace Fit
open Finset
variable {ι : Type} [Fintype ι] {L : Finset ℝ} {p q : Law ι}

/-- The objective of the linear program: the expected squared error of the random heights. -/
def cost (L : Finset ℝ) (D : Mat ι) (p : Law ι) : ℝ :=
  ∑ e, ∑ h ∈ L, p e h * (h - D e)^2

/-- `p` is an exact optimal solution of the linear program. -/
def Optimal (L : Finset ℝ) (D : Mat ι) (p : Law ι) :=
  Feasible L p ∧ ∀ q, Feasible L q → cost L D p ≤ cost L D q

end Fit
end

namespace Fit
open Finset
section Construction
variable {K : Type} [LinearOrder K]

/-- Pairs of consecutive elements of `B`. -/
def gaps (B : Finset K) := (B ×ˢ B).filter fun z =>
  z.1 < z.2 ∧ ∀ x ∈ B, x ≤ z.1 ∨ z.2 ≤ x

variable [Field K]
/-- The point `k/20` of the way from `l` to `r`. -/
def tick (l r : K) (k : ℕ) := l + (k:K) * (r-l) / 20

/-- `B` together with 19 equally spaced points between any two consecutive elements. -/
def mesh (B : Finset K) :=
  B ∪ (gaps B).biUnion (fun z => (Icc 1 19).image (tick z.1 z.2))

end Construction
end Fit

namespace Fit
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- One representative for every unordered pair. Other entries of the input are ignored. -/
def edges (ι : Type) [Fintype ι] [LinearOrder ι] :=
  (univ : Finset (ι × ι)).filter fun e => e.1 < e.2

section Generic
variable {K : Type} [LinearOrder K] [Zero K]
/-- The input values, with negative values replaced by zero. -/
def base (D : ι × ι → K) :=
  if (edges ι).Nonempty then (edges ι).image (fun e => max 0 (D e)) else {0}

theorem base_ne (D : ι × ι → K) : (base D).Nonempty := by
  unfold base
  split
  · exact Nonempty.image ‹_› _
  · simp

/-- The smallest value of `base D`. -/
def floorH (D : ι × ι → K) := (base D).min' (base_ne D)

/-- The input as a symmetric matrix. The diagonal is set to the smallest height, where it
adds nothing to the error. -/
def padded (D : ι × ι → K) (e : ι × ι) :=
  if e.1 = e.2 then floorH D else if e.1 < e.2 then D e else D e.swap

/-- Set the diagonal to zero. -/
def clean (U : ι × ι → K) (e : ι × ι) := if e.1 = e.2 then 0 else U e
end Generic

/-- The heights used by the linear program. -/
def grid {K : Type} [LinearOrder K] [Field K] (D : ι × ι → K) := mesh (base D)

noncomputable section
/-- The squared error, summed over unordered pairs. -/
def sse (D U : Mat ι) := ∑ e ∈ edges ι, (U e - D e)^2
end
end Fit

noncomputable section
namespace Fit
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- The output of the algorithm: the height at which two points first share a cluster. -/
def output (D : Mat ι) (f : ℝ → Forest ι) := clean (first (grid D) f)

/-- What is claimed about an output `U` for the input `D`. It is an ultrametric, its values
are heights of the linear program, it is positive off the diagonal if the input is, and its
squared error is at most 800 times that of any ultrametric `V`. -/
structure Guarantee (D U : Mat ι) : Prop where
  ultra : Ultra U
  height : ∀ i j, i ≠ j → U (i,j) ∈ grid D
  positive : (∀ e ∈ edges ι, 0 < D e) → ∀ i j, i ≠ j → 0 < U (i,j)
  compare : ∀ V : Mat ι, Ultra V → sse D U ≤ 800 * sse D V

variable {D : Mat ι} {p : Law ι} {f : ℝ → Forest ι} {Q : Forest ι}

/-- **Main theorem.** Take any exact optimum `p` of the linear program and any run of the
merging procedure on its fractional distances. Then the output satisfies `Guarantee`, and in
particular its squared error is at most 800 times the minimum. The input `D` is an arbitrary
real matrix. -/
theorem approximation (hp : Optimal (grid D) (padded D) p)
    (h : Run (tail (grid D) p) (grid D) f Q) : Guarantee D (output D f) := by
  sorry

/-- `U` is a possible output of the algorithm for the input `D`. -/
def Computed (D U : Mat ι) :=
  ∃ p f Q, Optimal (grid D) (padded D) p ∧ Run (tail (grid D) p) (grid D) f Q ∧
    U = output D f

/-- **The theorem is not vacuous.** For every input the algorithm has an output `U`, there is
an ultrametric `W` with the least squared error, and the error of `U` is at most 800 times
that of `W`. -/
theorem treefit_min (D : Mat ι) : ∃ U W, Computed D U ∧ Ultra U ∧ Ultra W ∧
    (∀ V, Ultra V → sse D W ≤ sse D V) ∧ sse D U ≤ 800 * sse D W := by
  sorry

end Fit
end
end
