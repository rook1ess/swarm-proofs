module
public import Visibility.TrialWitness
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Find

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
open SBM

def decode (i : ℕ) : Experiment :=
  ⟨i.unpair.1.unpair.1,i.unpair.1.unpair.2,i.unpair.2.unpair.1,i.unpair.2.unpair.2⟩

def code (E : Experiment) :=
  Nat.pair (Nat.pair E.arity E.order) (Nat.pair E.stretch E.precision)

@[simp] theorem decode_code (E : Experiment) : decode (code E) = E := by
  simp [code,decode,Nat.unpair_pair]

/-- For a finite prefix of the experiments require a uniform size bound
over all smaller label spaces and all models in an increasing compact box. -/
def calibrated (r n : ℕ) :=
  ∀ i q j : Fin (r+1), ∀ π : Grouping (Fin q.val) (Fin j.val),
    j.val < (decode i.val).claim →
    ∀ M ∈ box (Fin q.val) (tolerance r) (r+1) ∩ mergeSet π 1,
      prob (M.law n 1) ((decode i.val).test n) ≤ (tolerance r)^2

theorem eventually_calibrated (r : ℕ) :
    ∀ᶠ n in atTop, calibrated r n := by
  classical
  unfold calibrated
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro q
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro π
  by_cases h : j.val < (decode i.val).claim
  · have hh : Fintype.card (Fin j.val) < (decode i.val).claim := by simpa
    filter_upwards [test_null (decode i.val) π (tolerance_pos r)
      (show 1 ≤ (r:ℝ)+1 by simp) (pow_pos (tolerance_pos r) 2) hh] with n hn using fun _ => hn
  · exact Eventually.of_forall fun _ he => (h he).elim

open scoped Classical in
def horizon (n : ℕ) := Nat.findGreatest (fun r => calibrated r n) n

theorem horizon_large : Tendsto horizon atTop atTop := by
  classical
  refine tendsto_atTop.mpr fun r => ?_
  filter_upwards [eventually_ge_atTop r,eventually_calibrated r] with n hn h
  exact Nat.le_findGreatest (P := fun k => calibrated k n) hn h

theorem horizon_ok : ∀ᶠ n in atTop, calibrated (horizon n) n := by
  classical
  filter_upwards [eventually_calibrated 0] with n hn
  exact Nat.findGreatest_spec (P := fun k => calibrated k n) (Nat.zero_le n) hn

def excess (j n : ℕ) (g : Graph n) :=
  ∃ i : Fin (horizon n + 1), j < (decode i.val).claim ∧ (decode i.val).test n g

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).const_div_atTop 1

theorem no_excess {q j : ℕ} (M : SBM (Fin q)) (π : Grouping (Fin q) (Fin j))
    (hl : M.Classes π (M.leftLaw 1).val) :
    Tendsto (fun n => prob (M.law n 1) (excess j n)) atTop (𝓝 0) := by
  have hM := M.in_merge π zero_lt_one hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tolerance_zero.comp horizon_large) (Eventually.of_forall fun n => prob_nonneg _ _)
  filter_upwards [horizon_ok,horizon_large.eventually M.enters_box,
    horizon_large.eventually (eventually_ge_atTop (max q j))] with n h hb hj
  let r := horizon n
  let A := fun (i : Fin (r+1)) (g : Graph n) =>
    j < (decode i.val).claim ∧ (decode i.val).test n g
  have hr : max q j ≤ r := hj
  have hs (i : Fin (r+1)) : prob (M.law n 1) (A i) ≤ (tolerance r)^2 := by
    by_cases hi : j < (decode i.val).claim
    · exact (prob_mono (M.law n 1) (A := A i) (B := (decode i.val).test n) fun _ he => he.2).trans
        (h i ⟨q,by omega⟩ ⟨j,by omega⟩ π hi M ⟨hb,hM⟩)
    · have he : hit (A i) = fun _ => 0 := by funext g; simp [hit,A,hi]
      rw [prob,he,expect_const]
      exact sq_nonneg _
  apply (any_bound (M.law n 1) A hs).trans
  change _ ≤ tolerance r
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,tolerance]
  exact le_of_eq (by field_simp)

end Net
end Visibility
