module
public import Visibility.ColumnControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable [DecidableEq L] [NeZero n] (H : Side L Y)
  {a : ℝ}

def pointFeature (L : Type*) [DecidableEq L] (n : ℕ) (i : Fin n × L) :=
  indic (labelsAt n i.1) i.2

omit [NeZero n] in
theorem point_formula (C : ℝ) :
    pointBudget L n C Q = historyFactor (Fintype.card L) C * energy (pointFeature L n) Q := by
  simp only [pointBudget,cost,energy,Fintype.sum_prod_type,pointFeature,Finset.mul_sum]

theorem point_cov (hB : 1 ≤ B) {v : L → ℝ} (hv : ∀ i, |v i| ≤ B) :
    (∑ i : Fin n × L, (uniform (Fin n)).expect fun j =>
      Q.covariance (fun x => v (x j)) (pointFeature L n i)^2) ≤
      (Fintype.card L:ℝ)*(n*(B^4*(Fintype.card L:ℝ)^2*Side.burden Q)) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply le_trans _ (le_of_eq (by rw [← nsmul_eq_mul,← Finset.card_univ,
    ← Finset.sum_const]))
  apply Finset.sum_le_sum
  intro i _
  have he (_ : Fin n) (b : L) : |if b=i then (1:ℝ) else 0| ≤ B := by split <;> simp <;> linarith
  have hh := single_cov Q (uniform (Fin n)) (labelsAt n) (fun _ => hv) he
  rw [swap_expect,expect_uniform,Fintype.card_fin,div_le_iff₀ hn,mul_comm _ (n:ℝ)] at hh
  exact hh

def driftFactor (C a B q : ℝ) := historyFactor q C*(a⁻¹*(q*(B^4*q^2)))

theorem point_drift (ha : 0 < a) (hB : 1 ≤ B) (h : Band H a B)
    (hc : 0 ≤ C) :
    excess (site H n) (pointBudget L n C) Q ≤
      driftFactor C a B (Fintype.card L)*n*Side.burden Q := by
  have hv (y i) : |intensity H y i| ≤ B := by
    rw [abs_of_pos (intensity_pos H y i)];exact (h y i).2
  have he := (energy_gain Q H ha h (pointFeature L n)).trans
    (mul_le_mul_of_nonneg_left
      ((expect_mono H.base fun y => point_cov Q hB (hv y)).trans_eq (H.base.expect_const _))
      (inv_nonneg.mpr ha.le))
  have hp : 0 ≤ historyFactor (Fintype.card L) C := by unfold historyFactor retention;positivity
  rw [funext (fun Q : FiniteLaw (Labels n L) => point_formula Q C),excess_mul]
  apply (mul_le_mul_of_nonneg_left he hp).trans_eq
  unfold driftFactor;ring

end MarkFlow
end Visibility
