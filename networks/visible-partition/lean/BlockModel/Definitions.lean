module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The definitions of the statement

This is a copy of the definitions in `BlockModel/Challenge.lean`. Comparator checks that the two
agree.
-/

@[expose] public section
noncomputable section
namespace BlockModel
open Finset Filter Topology MeasureTheory
open scoped Classical Nat

/-! ### The network -/

/-- The probability of an edge between a vertex of community `a` and one of community `b`. The cut
at one plays no role when `n` is large. -/
def edge (q n : ℕ) (lam d : ℝ) (a b : Fin q) : ℝ :=
  min 1 (d * (1 + lam * ((if a = b then (q : ℝ) else 0) - 1)) / (n - 1))

/-- The probability that the communities are `σ` and the network is `G`. The communities of the
vertices are independent and uniform; given them, the pairs `i < j` are joined independently. -/
def joint (q n : ℕ) (lam d : ℝ) (σ : Fin n → Fin q) (G : SimpleGraph (Fin n)) : ℝ :=
  (∏ _i : Fin n, (1 / q : ℝ)) * ∏ i, ∏ j ∈ Ioi i,
    if G.Adj i j then edge q n lam d (σ i) (σ j) else 1 - edge q n lam d (σ i) (σ j)

/-- The random graph without communities: every pair is joined with probability `d / (n - 1)`. -/
def null (n : ℕ) (d : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∏ i, ∏ j ∈ Ioi i, if G.Adj i j then min 1 (d / (n - 1)) else 1 - min 1 (d / (n - 1))

/-- The relative entropy per vertex between the network, without labels, and the graph without
communities. -/
def divergence (q n : ℕ) (lam d : ℝ) : ℝ :=
  (∑ G, (∑ σ, joint q n lam d σ G) * Real.log ((∑ σ, joint q n lam d σ G) / null n d G)) / n

/-! ### Estimators -/

/-- An estimator computes a community for every vertex from the network. -/
abbrev Estimator (q n : ℕ) := SimpleGraph (Fin n) → Fin n → Fin q

/-- The accuracy of the labelling `τ`: the largest fraction of vertices, over all permutations of
the names of the communities, that it classifies correctly. -/
def accuracy {q n : ℕ} (σ τ : Fin n → Fin q) : ℝ :=
  ⨆ π : Equiv.Perm (Fin q), (#{i | σ i = π (τ i)} : ℝ) / n

/-- The probability that the estimator `T` has an accuracy of at least `1 / q + η`. -/
def success (q n : ℕ) (lam d η : ℝ) (T : Estimator q n) : ℝ :=
  ∑ σ, ∑ G, if 1 / q + η ≤ accuracy σ (T G) then joint q n lam d σ G else 0

/-- The optimal probability of an accuracy of at least `1 / q + η`. -/
def best (q : ℕ) (lam d η : ℝ) (n : ℕ) : ℝ := ⨆ T : Estimator q n, success q n lam d η T

/-! ### Belief propagation

In a large network the neighbourhood of a vertex looks like a tree in which every vertex has a
Poisson number of children with mean `d`. Take the probabilities of the `q` communities for the
root, given the tree and some information about distant vertices. This random vector is called a
posterior vector, and its law solves the equation of belief propagation. -/

/-- Vectors of probabilities of the `q` communities. -/
abbrev Vec (q : ℕ) := {u : Fin q → ℝ // (∀ a, 0 ≤ u a) ∧ ∑ a, u a = 1}

/-- The likelihood of community `a` for a vertex, relative to the graph without communities, if its
neighbours have the posterior vectors `u`. -/
def likelihood {q k : ℕ} (lam : ℝ) (u : Fin k → Vec q) (a : Fin q) : ℝ :=
  ∏ i, (1 + lam * (q * (u i).1 a - 1))

/-- The mean of the likelihoods of the communities. -/
def total {q k : ℕ} (lam : ℝ) (u : Fin k → Vec q) : ℝ := (∑ a, likelihood lam u a) / q

/-- The posterior vector of a vertex whose neighbours have the posterior vectors `u`. -/
def posterior {q k : ℕ} (lam : ℝ) (u : Fin k → Vec q) (a : Fin q) : ℝ :=
  likelihood lam u a / (q * total lam u)

/-- The mean of `f k` for a Poisson variable `k` with mean `d`. -/
def poisson (d : ℝ) (f : ℕ → ℝ) : ℝ := ∑' k : ℕ, Real.exp (-d) * (d ^ k / k !) * f k

/-- The law `μ` solves the equation of belief propagation. Take a Poisson number of neighbours whose
posterior vectors are independent with the law `μ`, as in the graph without communities, and weight
the outcome with its likelihood ratio `total lam u`. Then the posterior vector of the vertex has
the law `μ` again. The equation is tested on continuous functions `g`. -/
def IsFixed (q : ℕ) (lam d : ℝ) (μ : Measure (Vec q)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ a, ∫ u, u.1 a ∂μ = 1 / q) ∧
  ∀ g : (Fin q → ℝ) → ℝ, Continuous g → ∫ u, g u.1 ∂μ = poisson d fun k =>
    ∫ u : Fin k → Vec q, total lam u * g (posterior lam u) ∂Measure.pi fun _ => μ

/-- The function `Λ x = x log x - x + 1`. -/
def Λ (x : ℝ) : ℝ := x * Real.log x - x + 1

/-- The Bethe potential, as in formula (2.9) of the paper. -/
def potential (q : ℕ) (lam d : ℝ) (μ : Measure (Vec q)) : ℝ :=
  (poisson d fun k => ∫ u : Fin k → Vec q, Λ (total lam u) ∂Measure.pi fun _ => μ) -
    d / 2 * ∫ u, ∫ v, Λ (1 + lam * (q * ∑ a, u.1 a * v.1 a - 1)) ∂μ ∂μ

/-- The largest potential of a solution. -/
def F (q : ℕ) (lam d : ℝ) : ℝ := sSup {x | ∃ μ, IsFixed q lam d μ ∧ potential q lam d μ = x}

/-- The law is not concentrated on the vector `(1/q, …, 1/q)`. That vector always gives a solution,
which carries no information. -/
def Informative {q : ℕ} (μ : Measure (Vec q)) : Prop := ¬ ∀ᵐ u ∂μ, ∀ a, u.1 a = (1 / q : ℝ)

/-- The threshold `d_*`: the infimum of the mean degrees for which the equation of belief
propagation has an informative solution with non-negative potential. -/
def threshold (q : ℕ) (lam : ℝ) : ℝ :=
  sInf {d | 0 < d ∧ ∃ μ, IsFixed q lam d μ ∧ Informative μ ∧ 0 ≤ potential q lam d μ}

end BlockModel
