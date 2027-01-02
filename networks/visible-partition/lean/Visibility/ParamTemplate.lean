module
public import Visibility.QuotientMass
public import Visibility.StarPositions

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
open ScoreTest

/-- Tables of ordinary moments and moments of the edge-weighted pairs.
Only orders i,l ≤ 2D for D ≤ m enter the comparison. -/
structure Tables where
  single : ℕ → ℕ → ℝ
  pairs : ℕ → ℕ → ℕ → ℝ

structure Template (j : ℕ) where
  r : ℕ
  model : SBM (Fin r)
  group : Grouping (Fin r) (Fin j)
  position : ℕ → Fin r → ℝ

variable {j H m D : ℕ}

def cardinal (D : ℕ) := (2*(D:ℝ)+1) + (2*(D:ℝ)+1)^2
def penalty (D : ℕ) := 2^(D+1) * cardinal D

theorem cardinal_pos (D : ℕ) : 0 < cardinal D := by unfold cardinal; positivity
theorem penalty_pos (D : ℕ) : 0 < penalty D :=
  mul_pos (pow_pos (by norm_num) _) (cardinal_pos _)

def distance (P Q : Tables) (D : ℕ) :=
  (∑ i : Fin (2*D+1), |P.single D i.val - Q.single D i.val|) +
    ∑ i : Fin (2*D+1), ∑ l : Fin (2*D+1), |P.pairs D i.val l.val - Q.pairs D i.val l.val|

def loss (P Q : Tables) (m : ℕ) :=
  ∑ D ∈ Finset.range (m+1), distance P Q D / penalty D

theorem distance_nonneg (P Q : Tables) (D : ℕ) : 0 ≤ distance P Q D := by
  unfold distance
  positivity

theorem loss_nonneg (P Q : Tables) (m : ℕ) : 0 ≤ loss P Q m :=
  Finset.sum_nonneg fun D _ => div_nonneg (distance_nonneg P Q D) (penalty_pos D).le

theorem distance_bound {P Q : Tables} (h : loss P Q m ≤ H/Real.sqrt m) (hD : D ≤ m) :
    distance P Q D ≤ (H*penalty D)/Real.sqrt m := by
  have ha := Finset.single_le_sum (s := Finset.range (m+1))
    (f := fun l => distance P Q l / penalty l)
    (fun l _ => div_nonneg (distance_nonneg P Q l) (penalty_pos l).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
  rw [← div_mul_eq_mul_div]
  exact (div_le_iff₀ (penalty_pos _)).mp (ha.trans h)

namespace Template
variable (T : Template j)

def tables : Tables where
  single D := moment T.model.prior.weight (T.position D)
  pairs D := mixedMoment T.model.edgeWeight (T.position D) (T.position D)

def output : Estimate :=
  ⟨j,(T.model.quotient T.group).prior.weight,(T.model.quotient T.group).kernel⟩

structure Good (A : Tables) (m H : ℕ) : Prop where
  positive : 0 < H
  size : T.r ≤ H
  floor : ∀ i, 1/(H:ℝ) ≤ T.model.prior.weight i
  ceiling : ∀ i l, T.model.kernel i l ≤ H
  unit : ∀ D i, T.position D i ∈ Set.Icc (0:ℝ) 1
  gap : ∀ D, Across (T.position D) T.group.val (Net.unit D/H)
  fit : loss T.tables A m ≤ H/Real.sqrt m

theorem Good.weaken {T : Template j} {A : Tables} (h : T.Good A m H)
    {K : ℕ} (hk : H ≤ K) : T.Good A m K := by
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr h.positive
  have he : (H:ℝ) ≤ K := Nat.cast_le.mpr hk
  exact ⟨h.positive.trans_le hk,h.size.trans hk,
    fun i => (one_div_le_one_div_of_le hp he).trans (h.floor i),
    fun i l => (h.ceiling i l).trans he,h.unit,
    fun D i l hil => (div_le_div_of_nonneg_left (Net.unit_pos D).le hp he).trans (h.gap D i l hil),
    h.fit.trans (div_le_div_of_nonneg_right he (Real.sqrt_nonneg _))⟩

end Template

open scoped Classical in
def inferParams (j : ℕ) (A : Tables) (m : ℕ) : Estimate :=
  if h : ∃ H, ∃ T : Template j, T.Good A m H then
    (Classical.choose (Nat.find_spec h)).output
  else ⟨j,fun _ => 0,fun _ _ => 0⟩

theorem infer_size (j : ℕ) (A : Tables) (m : ℕ) : (inferParams j A m).size = j := by
  unfold inferParams
  split <;> rfl

theorem infer_good {A : Tables} {T : Template j} (h : T.Good A m H) :
    ∃ U : Template j, U.Good A m H ∧ inferParams j A m = U.output := by
  classical
  have he : ∃ K, ∃ U : Template j, U.Good A m K := ⟨H,T,h⟩
  refine ⟨_,(Classical.choose_spec (Nat.find_spec he)).weaken (Nat.find_min' he ⟨T,h⟩),?_⟩
  rw [inferParams,dite_eq_left he]

end RecoveryFit
end Visibility
