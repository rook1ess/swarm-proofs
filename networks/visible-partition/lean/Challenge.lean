module
public import Mathlib

@[expose] public section
/-!
# The finest visible partition of a sparse network

A network on `n` vertices is observed once. Every vertex has a hidden label, drawn independently
from a law `p` on a finite set. Two vertices with the labels `a` and `b` are joined with probability
`t * B a b / (n - 1)`, independently for all pairs. This is a stochastic block model with a bounded
mean degree. Nothing is assumed about the degrees or about symmetries between the labels. Which
labels can be told apart?

Merging the labels in each class of a partition gives a *quotient* of the model. A partition is
*equitable* if the labels of a class have the same mean intensity towards every class. Let `F t`
be the limit of the relative entropy per vertex between the network and the null model, in which
all intensities are equal to one. The answer is given by two partitions at every density `t`:

* `V_{t-}`, here `M.VMinus t`, is the coarsest equitable partition whose quotient has the same
  value `F t`. Its classes, and no finer ones, can be told apart with probability tending to one.
* `V_t`, here `M.V t`, is the coarsest one whose quotient also has the same right derivative of
  `F` at `t`. It describes what can be recovered with positive probability.

The theorems below are the main results of the paper *The finest visible partition of a sparse
network* for simple graphs with one type of edge:

* `visible_partitions`, `splitting_densities`: both partitions exist, they become finer as the
  density increases, and they change at finitely many densities (Theorem 1.1).
* `entropy_rate`: the relative entropy per vertex of a finite network differs from its limit `F`
  by `O(n^(-1/2))` (Theorem 1.6 (i)).
* `recovery`, `told_apart`: what can be recovered about the labels (Theorem 1.4).
* `learning`, `learning_rate`: one estimator, which knows nothing about the model, finds the
  quotient by `V_{t-}` with an error of order `n^(-1/2)`, and this order is optimal
  (Theorem 1.5 (i)).
* `contiguity`: no test distinguishes the network from that of the quotient by the partition just
  above `t` with error probabilities tending to zero (Theorem 1.9).

Not covered: in Theorem 1.1, the values of the two partitions for small and for large `t` and the
sharper bound for the number of changes that follows from them; in Theorem 1.6 (i), the same bound
for the mutual information; part (ii) of Theorems 1.5 and 1.6; the formula for `F` (Theorem 2.1);
several types of relations, and relations among more than two vertices. Scores and estimators are
deterministic here. The paper also allows randomized ones, which do no better. As in the paper,
all intensities are positive, and nothing is said about computing time.
-/

noncomputable section
namespace VisiblePartition
open Finset Filter Topology
open scoped Classical

universe u

/-- A model with a finite set `L` of labels. A vertex has the label `a` with probability `p a`, and
`B a b` is the relative intensity of edges between the labels `a` and `b`. -/
structure Model (L : Type u) [Fintype L] where
  p : L → ℝ
  B : L → L → ℝ
  p_pos : ∀ a, 0 < p a
  p_sum : ∑ a, p a = 1
  B_pos : ∀ a b, 0 < B a b
  B_symm : ∀ a b, B a b = B b a

/-- The relative entropy `D(P ‖ Q)` of two laws on a finite set, if `P` vanishes wherever `Q` does.
Below this is the case for all large `n`. -/
def KL {X : Type*} [Fintype X] (P Q : X → ℝ) : ℝ := ∑ x, P x * Real.log (P x / Q x)

/-- The null model: every pair `i < j` is joined with probability `t / (n - 1)`. -/
def null (n : ℕ) (t : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∏ i, ∏ j ∈ Ioi i, if G.Adj i j then min 1 (t / (n - 1)) else 1 - min 1 (t / (n - 1))

namespace Model
variable {L : Type u} [Fintype L] (M : Model L)

/-! ### The network -/

/-- The probability of an edge between vertices with the labels `a` and `b`. The cut at one plays
no role when `n` is large. -/
def edge (n : ℕ) (t : ℝ) (a b : L) : ℝ := min 1 (t * M.B a b / (n - 1))

/-- The probability that the labels are `σ` and the network is `G`. The labels are independent with
the law `p`; given the labels, the pairs `i < j` are joined independently. -/
def joint (n : ℕ) (t : ℝ) (σ : Fin n → L) (G : SimpleGraph (Fin n)) : ℝ :=
  (∏ i, M.p (σ i)) * ∏ i, ∏ j ∈ Ioi i,
    if G.Adj i j then M.edge n t (σ i) (σ j) else 1 - M.edge n t (σ i) (σ j)

/-- The law of the network. The labels are not observed. -/
def law (n : ℕ) (t : ℝ) (G : SimpleGraph (Fin n)) : ℝ := ∑ σ, M.joint n t σ G

/-- The probability of an event that depends on the labels `σ` and the network `G`. -/
def prob (n : ℕ) (t : ℝ) (A : (Fin n → L) → SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ σ, ∑ G, if A σ G then M.joint n t σ G else 0

/-- The expectation of a quantity that depends on the labels `σ` and the network `G`. -/
def mean (n : ℕ) (t : ℝ) (X : (Fin n → L) → SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ σ, ∑ G, M.joint n t σ G * X σ G

/-- The relative entropy per vertex between the network and the null model. -/
def entropy (n : ℕ) (t : ℝ) : ℝ := KL (M.law n t) (null n t) / n

/-- The limit `F` of the relative entropy per vertex. By `entropy_rate` the limit exists. -/
def F (t : ℝ) : ℝ := limUnder atTop fun n => M.entropy n t

/-- The right derivative of `F`. By `entropy_rate` it exists. -/
def slope (t : ℝ) : ℝ := derivWithin M.F (Set.Ici t) t

/-! ### Partitions of the labels

A partition is a `Setoid L`. In Mathlib's order `r ≤ s` means that `r` is finer than or equal to
`s`, so the greatest element of a set of partitions is the coarsest one. -/

/-- The probability of a class. -/
def mass (r : Setoid L) (c : Quotient r) : ℝ := ∑ a with Quotient.mk r a = c, M.p a

theorem mass_pos (r : Setoid L) (c : Quotient r) : 0 < M.mass r c := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep c
  exact sum_pos (fun b _ => M.p_pos b) ⟨a, by simp⟩

/-- The quotient of the model by a partition. Its labels are the classes, with their probabilities,
and the intensity between two classes is the mean intensity between their labels. -/
def quotient (r : Setoid L) : Model (Quotient r) where
  p := M.mass r
  B c d := (∑ a with Quotient.mk r a = c, ∑ b with Quotient.mk r b = d,
    M.p a * M.p b * M.B a b) / (M.mass r c * M.mass r d)
  p_pos := M.mass_pos r
  p_sum := (sum_fiberwise univ (Quotient.mk r) M.p).trans M.p_sum
  B_pos c d := by
    have ne (c : Quotient r) : (univ.filter fun a => Quotient.mk r a = c).Nonempty := by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep c
      exact ⟨a, by simp⟩
    exact div_pos (sum_pos (fun a _ => sum_pos (fun b _ =>
      mul_pos (mul_pos (M.p_pos a) (M.p_pos b)) (M.B_pos a b)) (ne d)) (ne c))
      (mul_pos (M.mass_pos r c) (M.mass_pos r d))
  B_symm c d := by
    rw [sum_comm, mul_comm (M.mass r c)]
    exact congrArg (· / _) (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [M.B_symm b a, mul_comm (M.p b)])

/-- A partition is equitable if the labels of a class have the same mean intensity towards every
class. -/
def Equitable (r : Setoid L) : Prop :=
  ∀ a a', r a a' → ∀ c : Quotient r,
    ∑ b with Quotient.mk r b = c, M.p b * M.B a b = ∑ b with Quotient.mk r b = c, M.p b * M.B a' b

/-- `V_{t-}`, the coarsest equitable partition whose quotient has the same limit `F t`. It is
defined as the join of all of them; `visible_partitions` says that the join is one of them. -/
def VMinus (t : ℝ) : Setoid L := sSup {r | M.Equitable r ∧ (M.quotient r).F t = M.F t}

/-- `V_t`, the coarsest equitable partition whose quotient has the same limit `F t` and the same
right derivative of `F` at `t`. -/
def V (t : ℝ) : Setoid L :=
  sSup {r | M.Equitable r ∧ (M.quotient r).F t = M.F t ∧ (M.quotient r).slope t = M.slope t}

/-- The mean of a function of the labels over a class. -/
def classMean (r : Setoid L) (f : L → ℝ) (c : Quotient r) : ℝ :=
  (∑ a with Quotient.mk r a = c, M.p a * f a) / M.mass r c

end Model

/-! ### Scores and estimates -/

/-- A score computes a number in `[-1, 1]` for every vertex from the network. -/
abbrev Score (n : ℕ) := SimpleGraph (Fin n) → Fin n → Set.Icc (-1 : ℝ) 1

/-- The success `|n⁻¹ ∑ xᵢ f(σᵢ)|` of the numbers `x` at recovering `f` if the labels are `σ`. -/
def success {L : Type u} {n : ℕ} (f : L → ℝ) (σ : Fin n → L) (x : Fin n → Set.Icc (-1 : ℝ) 1) :
    ℝ := |(∑ i, (x i : ℝ) * f (σ i)) / n|

/-- The mean of `x` over the vertices with the label `a`, zero if there are none. -/
def labelMean {L : Type u} {n : ℕ} (σ : Fin n → L) (x : Fin n → Set.Icc (-1 : ℝ) 1) (a : L) : ℝ :=
  (∑ i with σ i = a, (x i : ℝ)) / #{i | σ i = a}

/-- The largest probability, over all scores, that the success exceeds `ε`. -/
def Model.best {L : Type u} [Fintype L] (M : Model L) (t : ℝ) (f : L → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  ⨆ x : Score n, M.prob n t fun σ G => ε < success f σ (x G)

/-- An estimate of a model: the number of labels, their probabilities and the intensities. The
numbers `p` need not add up to one. -/
structure Estimate where
  size : ℕ
  p : Fin size → ℝ
  D : Fin size → Fin size → ℝ

/-- The estimate has the right number of labels and, after renaming them, every probability `p a`
and every intensity `t * B a b` is estimated with an error of at most `δ`. -/
def Estimate.Within {L : Type u} [Fintype L] (e : Estimate) (M : Model L) (t δ : ℝ) : Prop :=
  ∃ π : L ≃ Fin e.size,
    (∀ a, |e.p (π a) - M.p a| ≤ δ) ∧ ∀ a b, |e.D (π a) (π b) - t * M.B a b| ≤ δ

/-! ### The theorems -/

variable {L : Type u} [Fintype L] (M : Model L) {t : ℝ}

/-- **The visible partitions** (Theorem 1.1). At every density both partitions have the property by
which they are defined, and they are the coarsest ones that have it. They become finer as the
density increases, and `V_{t-}` is the value of `V_s` for all `s < t` close to `t`. -/
theorem visible_partitions (ht : 0 < t) :
    IsGreatest {r | M.Equitable r ∧ (M.quotient r).F t = M.F t} (M.VMinus t) ∧
    IsGreatest {r | M.Equitable r ∧ (M.quotient r).F t = M.F t ∧
      (M.quotient r).slope t = M.slope t} (M.V t) ∧
    M.V t ≤ M.VMinus t ∧ (∀ s, 0 < s → s < t → M.VMinus t ≤ M.V s) ∧
    ∀ᶠ s in 𝓝[<] t, M.V s = M.VMinus t := by
  sorry

/-- **Splitting densities** (Theorem 1.1). These are the densities near which the partition `V_s` is
not constant. There are fewer of them than labels. -/
theorem splitting_densities :
    {t | 0 < t ∧ ¬ ∀ᶠ s in 𝓝 t, M.V s = M.V t}.Finite ∧
    {t | 0 < t ∧ ¬ ∀ᶠ s in 𝓝 t, M.V s = M.V t}.ncard < Fintype.card L := by
  sorry

/-- **Finite networks** (Theorem 1.6 (i), and the existence of the limit `F`). Uniformly for
densities in a compact subset of `(0, ∞)`, the relative entropy per vertex differs from `F` by at
most a constant over `√n`. Moreover `F` has a right derivative at every density. -/
theorem entropy_rate :
    (∀ a b, 0 < a → ∃ C, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc a b, |M.entropy n t - M.F t| ≤ C / √n) ∧
    ∀ t, 0 < t → DifferentiableWithinAt ℝ M.F (Set.Ici t) t := by
  sorry

/-- **Recovery** (Theorem 1.4). Let `f` be a function of the labels. Unlike in the paper, its mean
need not be zero.
* If `f` has a non-zero mean on some class of `V_{t-}`, some scores have a success above a positive
  constant with probability tending to one.
* If `f` has mean zero on the classes of `V_{t-}` but not on all classes of `V_t`, the optimal
  probability of a success above `ε` stays away from `0` and from `1`, for all small `ε > 0`.
* If `f` has mean zero on all classes of `V_t`, the expected success of all scores tends to zero. -/
theorem recovery (ht : 0 < t) (f : L → ℝ) :
    ((∃ c, M.classMean (M.VMinus t) f c ≠ 0) → ∃ ε > 0, ∃ x : ∀ n, Score n,
      Tendsto (fun n => M.prob n t fun σ G => ε < success f σ (x n G)) atTop (𝓝 1)) ∧
    ((∀ c, M.classMean (M.VMinus t) f c = 0) → (∃ c, M.classMean (M.V t) f c ≠ 0) →
      ∀ᶠ ε in 𝓝[>] 0, 0 < liminf (M.best t f ε) atTop ∧ limsup (M.best t f ε) atTop < 1) ∧
    ((∀ c, M.classMean (M.V t) f c = 0) → ∀ x : ∀ n, Score n,
      Tendsto (fun n => M.mean n t fun σ G => success f σ (x n G)) atTop (𝓝 0)) := by
  sorry

/-- **Telling two labels apart** (after Theorem 1.4). Some scores have different means on the
vertices with label `a` and on those with label `b`, by more than a constant and with probability
tending to one, if and only if `a` and `b` lie in different classes of `V_{t-}`. -/
theorem told_apart (ht : 0 < t) (a b : L) :
    (∃ ε > 0, ∃ x : ∀ n, Score n, Tendsto (fun n => M.prob n t fun σ G =>
      ε < |labelMean σ (x n G) a - labelMean σ (x n G) b|) atTop (𝓝 1)) ↔ ¬ M.VMinus t a b := by
  sorry

/-- **Learning from one network** (Theorem 1.5 (i)). One sequence of maps, the same for all models
and densities, estimates the number of classes of `V_{t-}`, their probabilities and the intensities
between them. For every `η > 0` the error is at most a constant over `√n` with probability at least
`1 - η`, for all large `n`. -/
theorem learning : ∃ T : ∀ n, SimpleGraph (Fin n) → Estimate,
    ∀ (L : Type u) [Fintype L] (M : Model L) (t : ℝ), 0 < t → ∀ η > 0, ∃ C, ∀ᶠ n : ℕ in atTop,
      1 - η ≤ M.prob n t fun _ G => (T n G).Within (M.quotient (M.VMinus t)) t (C / √n) := by
  sorry

/-- **The rate is optimal** (Theorem 1.5 (i)). Every sequence of estimators, even one that depends
on the model, has an error of smaller order than `1 / √n` for at most countably many densities. -/
theorem learning_rate (T : ∀ n, SimpleGraph (Fin n) → Estimate) :
    {t | 0 < t ∧ ∀ δ > 0, Tendsto (fun n => M.prob n t fun _ G =>
      (T n G).Within (M.quotient (M.VMinus t)) t (δ / √n)) atTop (𝓝 1)}.Countable := by
  sorry

/-- **Contiguity** (Theorem 1.9). Let `r` be the partition `V_s` for the densities `s > t` close to
`t`. The laws of the network and of the network of the quotient by `r` have bounded relative
entropy in both directions; the paper states this only for the first one. The laws are mutually
contiguous: the probabilities of a sequence of events tend to zero under one of them if and only
if they do under the other. -/
theorem contiguity (ht : 0 < t) :
    ∃ r : Setoid L, (∀ᶠ s in 𝓝[>] t, M.V s = r) ∧
      (∃ C, ∀ᶠ n in atTop, KL (M.law n t) ((M.quotient r).law n t) ≤ C ∧
        KL ((M.quotient r).law n t) (M.law n t) ≤ C) ∧
      ∀ A : ∀ n, Set (SimpleGraph (Fin n)),
        Tendsto (fun n => ∑ G with G ∈ A n, M.law n t G) atTop (𝓝 0) ↔
        Tendsto (fun n => ∑ G with G ∈ A n, (M.quotient r).law n t G) atTop (𝓝 0) := by
  sorry

end VisiblePartition
