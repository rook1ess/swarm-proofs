module
public import Mathlib

@[expose] public section
/-!
# The recovery threshold of the symmetric block model

The `n` vertices of a network are divided at random into `q` communities. Two vertices are joined
with probability `d / (n - 1) * (1 + lam * (q - 1))` if they belong to the same community, and with
probability `d / (n - 1) * (1 - lam)` otherwise, independently for all pairs. This is the symmetric
stochastic block model with mean degree `d`; here `0 < lam < 1`, so that edges inside communities
are more likely. *Weak recovery* means to classify more than a fraction `1 / q + η` of the vertices
correctly, for a fixed `η > 0` and up to the names of the communities.

Efficient algorithms achieve this if `d * lam ^ 2 > 1`, above the Kesten–Stigum threshold. Decelle,
Krzakala, Moore and Zdeborová predicted in 2011 that for many communities it is possible at lower
degrees. The theorems below determine the exact threshold, without regard to computing time, for
all `q ≥ 5` and `0 < lam < 1`. They come from the paper *The finest visible partition of a sparse
network*, mainly from Theorem 1.7.

* `threshold_bounds`: the threshold `d_*` lies in the interval `[1 / lam, 1 / lam ^ 2)`
  (Theorem 1.7 (i) and (iii)).
* `threshold_iff`: it is given by the equation of belief propagation (Theorem 1.7).
* `recovery_above`, `no_recovery_below`, `at_threshold`: weak recovery succeeds with probability
  tending to one if `d > d_*`. If `d < d_*`, every estimator fails. At `d = d_*` the optimal
  probability of success stays away from `0` and from `1` (Theorem 1.7).
* `divergence_rate`: for every `q ≥ 2`, the relative entropy per vertex between the network and the
  random graph without communities differs by `O(n^(-1/2))` from the largest Bethe potential of a
  solution of the equation (Theorem 1.6 (i) and formula (2.9)).
* `divergence_pos`: this limit is positive exactly for `d > d_*` (Proposition 11.1).
* `weak_signal`: `lam ^ 2 * d_*` converges to a number in `(0, 1)` as `lam` decreases to zero (part
  of Theorem 1.7 (iii)).

Not covered: `q ≤ 4` and `lam < 0` in Theorem 1.7, communities of exactly equal size, the formula
for the limit in `weak_signal`, and the bound of Theorem 1.6 (i) for the mutual information.
Estimators are deterministic here. The paper also allows randomized ones, which do no better.
Nothing is said about computing time.
-/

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

/-! ### The theorems -/

variable {q : ℕ} {lam d : ℝ}

/-- **The threshold lies strictly below the Kesten–Stigum value** `1 / lam ^ 2`, and it is at least
`1 / lam` (Theorem 1.7 (i) and (iii)). -/
theorem threshold_bounds (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) :
    1 / lam ≤ threshold q lam ∧ threshold q lam < 1 / lam ^ 2 := by
  sorry

/-- **Belief propagation** (Theorem 1.7 and Proposition 11.1). At every mean degree `d ≥ d_*`, and
only there, the equation of belief propagation has an informative solution with non-negative
potential. In particular the infimum in the definition of `d_*` is attained. -/
theorem threshold_iff (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) (hd : 0 < d) :
    threshold q lam ≤ d ↔
      ∃ μ, IsFixed q lam d μ ∧ Informative μ ∧ 0 ≤ potential q lam d μ := by
  sorry

/-- **Recovery above the threshold** (Theorem 1.7). Some estimators have an accuracy of at least
`1 / q + η`, for some `η > 0`, with probability tending to one. -/
theorem recovery_above (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) (hd : threshold q lam < d) :
    ∃ η > 0, ∃ T : ∀ n, Estimator q n,
      Tendsto (fun n => success q n lam d η (T n)) atTop (𝓝 1) := by
  sorry

/-- **No recovery below the threshold** (Theorem 1.7). For every sequence of estimators and every
`η > 0`, the probability of an accuracy of at least `1 / q + η` tends to zero. -/
theorem no_recovery_below (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) (hd : 0 < d)
    (hd' : d < threshold q lam) (T : ∀ n, Estimator q n) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => success q n lam d η (T n)) atTop (𝓝 0) := by
  sorry

/-- **At the threshold** (Theorem 1.7 (i)) the optimal probability of an accuracy of at least
`1 / q + η` stays away from `0` and from `1`, for all small `η > 0`. -/
theorem at_threshold (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) :
    ∀ᶠ η in 𝓝[>] 0, 0 < liminf (best q lam (threshold q lam) η) atTop ∧
      limsup (best q lam (threshold q lam) η) atTop < 1 := by
  sorry

/-- **The relative entropy** (Theorem 1.6 (i) and formula (2.9) for this model). Uniformly for
`0 < d ≤ D` the relative entropy per vertex differs from `F` by at most a constant over `√n`, and
`F` is the largest potential of a solution. -/
theorem divergence_rate (hq : 2 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) :
    (∀ D, ∃ C, ∀ᶠ n : ℕ in atTop, ∀ d, 0 < d → d ≤ D →
      |divergence q n lam d - F q lam d| ≤ C / √n) ∧
    ∀ d, 0 < d → IsGreatest {x | ∃ μ, IsFixed q lam d μ ∧ potential q lam d μ = x} (F q lam d) := by
  sorry

/-- The limit of the relative entropy per vertex is positive if and only if `d > d_*`
(Proposition 11.1). -/
theorem divergence_pos (hq : 5 ≤ q) (h₀ : 0 < lam) (h₁ : lam < 1) (hd : 0 < d) :
    0 < F q lam d ↔ threshold q lam < d := by
  sorry

/-- **Weak signals** (part of Theorem 1.7 (iii)). As `lam` decreases to zero, the ratio of the
threshold and the Kesten–Stigum value converges to a number strictly between zero and one. -/
theorem weak_signal (hq : 5 ≤ q) :
    ∃ τ, 0 < τ ∧ τ < 1 ∧ Tendsto (fun lam => lam ^ 2 * threshold q lam) (𝓝[>] 0) (𝓝 τ) := by
  sorry

end BlockModel
