module
public import Visibility.ClockApproximants

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
universe v u
open Real Visibility.Star
variable {L : Type u} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

variable {T U D s z : ℝ}

open GraphKL
variable (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (sm : Small (t/n) b)


def rawCap (n : ℕ) (d b : ℝ) :=
  (Fintype.card (Edge n):ℝ)*(edgeCost d b+(2*b+1)^2)

theorem rawCap_nonneg (n : ℕ) (hd : 0 < d) (hb : 0 < b) : 0 ≤ rawCap n d b := by
  have := cost_pos hd hb
  unfold rawCap
  positivity

include hd hw sm in
omit [Nonempty L] [DecidableEq L] [NeZero n] in
theorem raw_control (P : FiniteLaw (Labels n L)) :
    |M.rawG t P| ≤ rawCap n d b := by
  have he := rate_error P hd sm (M.edge_box hw)
  have hc := cost_pos hd sm.hpos
  have hv : |prediction P (M.weights n) (t/n)| ≤
      (Fintype.card (Edge n):ℝ)*(2*b+1)^2 := by
    rw [prediction_condition]
    apply abs_expect_le
    intro g
    unfold edgeInfo
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _ : Edge n, (2*b+1)^2)
    · exact Finset.sum_le_sum fun i _ => lambda_range hd sm.top
        (mean_range _ hd sm.top (fun x => M.edge_box hw x i))
    simp
  rw [rawCap,mul_add]
  unfold rawG
  have hh := (abs_sub_abs_le_abs_sub _ _).trans he
  linarith only [hv,hh,mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hc.le sm.domain.2.le) (Nat.cast_nonneg (α := ℝ) (Fintype.card (Edge n)))]

def clockSlope (n : ℕ) [NeZero n] (t z : ℝ) :=
  observed (M.iid n) (W.column n) (MarkFlow.site H n) n (M.rawG t) z / (n:ℝ)^2

include hd hw sm in
omit [Nonempty L] [DecidableEq L] in
theorem clock_slope_limit (hz : 0 ≤ z) :
    Tendsto (fun p => graphSlope M (augmented W H n z p) t n) (𝓝[>] 0)
      (𝓝 (clockSlope M W H n t z)) := by
  have he := packet_limit H (M.rawG t) (M.iid n) (W.column n) hz
    ⟨_,rawCap_nonneg n hd sm.hpos,raw_control M hd hw sm⟩
  apply (he.div_const ((n:ℝ)^2)).congr'
  filter_upwards with p
  exact congrArg (fun a : ℝ => a/(n:ℝ)^2)
    ((W.column_append (packet H n z p) n).condition_eq (M.iid n) (M.rawG t))

end ReplicaMetric
end Visibility
