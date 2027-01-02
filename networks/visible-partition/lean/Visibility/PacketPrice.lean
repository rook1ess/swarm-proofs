module
public import Visibility.BatchCharges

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

variable [NeZero n] {O : Type*} [Fintype O] (S : Side L Y) (H : Side L Z)
    (U : Side L O) (hu : ∀ i j, M.kernel i j ≤ b) {z : ℝ}

open DegreeTest
variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)

variable (R : Side L Y) (hn : n*p ∈ Set.Ioo (0:ℝ) 1) (G : Side (Labels n L) O)


theorem price_packet_limit (hz : 0 ≤ z) :
    Tendsto (fun p => (G.append ((packet R n z p).column n)).info Q/n)
      (𝓝[>] 0) (𝓝 (fieldPrice Q G (site R n) n z)) := by
  obtain ⟨B,hB,h⟩ := bound_exists (site R n)
  have hs := charge_limit_gate Q G (site R n) (mul_nonneg (Nat.cast_nonneg n) hz)
  have hh : Tendsto (fun p => (G.append ((packet R n z p).column n)).info Q -
      charges Q G (lowGate (site R n) p) (slots (n*z) p)) (𝓝[>] 0) (𝓝 0) := by
    have he := (gate_zero.const_mul (n*z)).mul_const ((1+n*z)*(2*B))
    rw [mul_zero,zero_mul] at he
    apply squeeze_zero_norm' _ he
    filter_upwards [positive_gate] with p hp
    rw [Real.norm_eq_abs,lowGate,dite_eq_left hp]
    exact price_packet_error Q hp R G hz hB h
  simpa only [sub_add_cancel,zero_add,fieldPrice] using (hh.add hs).div_const (n:ℝ)

include sm hu in
theorem price_data_limit (hz : 0 ≤ z) :
    Tendsto (fun p => ReplicaMetric.graphCost M (augmented S H n z p) t n)
      (𝓝[>] 0) (𝓝 (priceGraph M S H n t z)) := by
  rw [priceGraph_eq M sm S H hu]
  apply (price_packet_limit (M.iid n) H (baseData M S sm hu) hz).congr'
  filter_upwards with p
  rw [ReplicaMetric.graph_cost_eq M _ sm hu,(data_exchange M sm S H hu p z).info_eq,
    baseData,(Side.Iso.comm (M.network sm hu) _).info_eq]

variable {m : ℕ} [NeZero m]

theorem change_slots (n m : ℕ) [NeZero n] [NeZero m] (z p : ℝ) :
    slots (n*z) (n*(p/m)) = slots (m*z) p := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [slots,slots,mul_div_mul_left _ _ hn.ne',div_div_eq_mul_div,mul_comm z]

theorem price_other_size (n m : ℕ) [NeZero n] [NeZero m] (t z p : ℝ) :
    ReplicaMetric.graphCost M (augmented S H n z (n*(p/m))) t n =
      ReplicaMetric.graphCost M (augmented S H m z p) t n := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold augmented packet
  rw [change_slots,mul_div_cancel_left₀ _ hn.ne']

include sm hu in
theorem price_common_limit (m : ℕ) [NeZero m] (hz : 0 ≤ z) :
    Tendsto (fun p => ReplicaMetric.graphCost M (augmented S H m z p) t n)
      (𝓝[>] 0) (𝓝 (priceGraph M S H n t z)) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hh : Tendsto (fun p : ℝ => n*(p/m)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [zero_div,mul_zero] using
      ((gate_zero.div_const (m:ℝ)).const_mul (n:ℝ)),positive_gate.mono fun _ hp =>
        mul_pos hn (local_probability hp m).1⟩
  exact ((price_data_limit M sm S H hu hz).comp hh).congr (price_other_size M S H n m t z)

end MarkFlow
end Visibility
