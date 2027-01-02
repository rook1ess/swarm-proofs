module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Setoid.Basic

/-!
# The definitions of the statement

This is a copy of the definitions in `Challenge.lean`. Comparator checks that the two agree. The
file `CompletePartialOrder` is imported so that `sSup` is read in the same way as there.
-/

@[expose] public section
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

end VisiblePartition
