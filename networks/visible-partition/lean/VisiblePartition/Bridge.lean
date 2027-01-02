module
public import VisiblePartition.Definitions
public import VisiblePartition.Graphs
public import Visibility.GroupsVisible
public import Visibility.RateError
public import Visibility.RateLimit
public import Visibility.UniversalEstimate

/-!
# The models of the statement and those of the proof

Probabilities, expectations and relative entropies of the statement at the density `t` are those of
the proof at the density `shift n t = t * n / (n - 1)`.
-/

@[expose] public section
noncomputable section
namespace VisiblePartition
open Finset Filter Topology
open scoped Classical
open Astra (FiniteLaw Edge clip coin Controls)
open Visibility (SBM Grouping)

universe u

/-! ### Models -/

namespace Model
variable {L : Type u} [Fintype L] (M : Model L) {n : ℕ} {t : ℝ}

/-- The model in the form used by the proof. -/
def sbm : SBM L where
  prior := ⟨M.p, fun a => (M.p_pos a).le, M.p_sum⟩
  kernel := M.B
  positive := M.B_pos
  symmetric := M.B_symm
  full := M.p_pos

theorem edge_eq (hn : 2 ≤ n) (ht : 0 ≤ t) (a b : L) :
    M.edge n t a b = clip (shift n t * M.B a b / n) :=
  clip_shift hn (mul_nonneg ht (M.B_pos a b).le)

theorem joint_eq (hn : 2 ≤ n) (ht : 0 ≤ t) (σ : Fin n → L) (G : SimpleGraph (Fin n)) :
    M.joint n t σ G = (M.sbm.joint n (shift n t)).weight (σ, enc n G) := by
  unfold joint
  rw [prod_pairs fun i j =>
    if G.Adj i j then M.edge n t (σ i) (σ j) else 1 - M.edge n t (σ i) (σ j)]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun e _ => factor_eq G e (M.edge_eq hn ht _ _))

theorem law_eq (hn : 2 ≤ n) (ht : 0 ≤ t) (G : SimpleGraph (Fin n)) :
    M.law n t G = (M.sbm.law n (shift n t)).weight (enc n G) :=
  Finset.sum_congr rfl fun σ _ => M.joint_eq hn ht σ G

theorem prob_eq (hn : 2 ≤ n) (ht : 0 ≤ t) (A : (Fin n → L) → SimpleGraph (Fin n) → Prop) :
    M.prob n t A = Visibility.prob (M.sbm.joint n (shift n t))
      fun z => A z.1 ((enc n).symm z.2) := by
  unfold prob Visibility.prob FiniteLaw.expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_graphs]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [M.joint_eq hn ht, Equiv.apply_symm_apply]
  unfold Visibility.hit
  by_cases h : A σ ((enc n).symm g) <;> simp [h]

theorem mean_eq (hn : 2 ≤ n) (ht : 0 ≤ t) (X : (Fin n → L) → SimpleGraph (Fin n) → ℝ) :
    M.mean n t X = (M.sbm.joint n (shift n t)).expect
      fun z => X z.1 ((enc n).symm z.2) := by
  unfold mean FiniteLaw.expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_graphs]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [M.joint_eq hn ht, Equiv.apply_symm_apply]

end Model

theorem kl_eq {n : ℕ} (P Q : FiniteLaw (Astra.Graph n)) :
    KL (fun G => P.weight (enc n G)) (fun G => Q.weight (enc n G)) = Visibility.Pin.KL P Q :=
  (enc n).sum_comp fun g => P.weight g * Real.log (P.weight g / Q.weight g)

theorem null_eq {n : ℕ} {t : ℝ} (hn : 2 ≤ n) (ht : 0 ≤ t) (G : SimpleGraph (Fin n)) :
    null n t G = Astra.Binary.nullMass (Edge n) (shift n t / n) (enc n G) := null_mass hn ht G

theorem Model.entropy_eq {L : Type u} [Fintype L] (M : Model L) {n : ℕ} {t : ℝ} (hn : 2 ≤ n)
    (ht : 0 < t) (hn' : t < n - 1) : M.entropy n t = M.sbm.entropy n (shift n t) := by
  rw [Astra.Model.entropy_formula _ _ _ fun g => Astra.Binary.null_pos (shift_unit hn ht hn') g,
    Model.entropy]
  congr 1
  unfold KL
  simp only [M.law_eq hn ht.le, null_eq hn ht.le]
  exact (enc n).sum_comp fun g => (M.sbm.law n (shift n t)).weight g *
    Real.log ((M.sbm.law n (shift n t)).weight g / Astra.Binary.nullMass (Edge n) (shift n t / n) g)

/-! ### Two nearby densities -/

section transfer
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {P Q : ∀ n, FiniteLaw (Ω n)} {C : ℝ}
  {A : ∀ n, Ω n → Prop}

theorem zero_transfer (h : ∀ᶠ n in atTop, Controls (P n) (Q n) C)
    (ha : Tendsto (fun n => Visibility.prob (P n) (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => Visibility.prob (Q n) (A n)) atTop (𝓝 0) :=
  mean_transfer one_pos (fun n z => Visibility.hit_mem (A n) z) h ha

theorem one_transfer (h : ∀ᶠ n in atTop, Controls (P n) (Q n) C)
    (ha : Tendsto (fun n => Visibility.prob (P n) (A n)) atTop (𝓝 1)) :
    Tendsto (fun n => Visibility.prob (Q n) (A n)) atTop (𝓝 1) :=
  (Visibility.vanishes_neg_iff Q A).mp
    (zero_transfer h ((Visibility.vanishes_neg_iff P A).mpr ha))

end transfer

theorem both_controls {L : Type u} [Fintype L] (N : SBM L) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Controls (N.joint n t) (N.joint n (shift n t)) C ∧
      Controls (N.joint n (shift n t)) (N.joint n t) C :=
  near_controls N.toModel ht

end VisiblePartition
