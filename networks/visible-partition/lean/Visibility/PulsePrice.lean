module
public import Visibility.PacketPrice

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


def pulsePrice (z : ℝ) (u : Msg X) := poissonAverage (charges (state u) W V) z

theorem charge_lip (h : ∀ Q, |V.info Q| ≤ B) {u : ℝ} (hu : 0 ≤ u) (hz : u ≤ z) :
    |poissonAverage (charges P W V) z-poissonAverage (charges P W V) u| ≤ B*(z-u) := by
  rcases hz.eq_or_lt with h'|h'
  · simp [h']
  have he := field_deriv P W V (show (0:ℝ)<1 by norm_num)
  obtain ⟨r,hr,hg⟩ := exists_hasDerivAt_eq_slope _ _ h'
    (fun r _ => (he r).continuousAt.continuousWithinAt) (fun r _ => he r)
  have h₁ := observed_nonneg P W V zero_le_one (hu.trans hr.1.le) (F := V.info)
    (bound_exists V) (fun Q => V.info_pos Q)
  have h₂ := observed_le P W V zero_le_one (hu.trans hr.1.le) (F := V.info)
    (bound_exists V) (fun Q => (le_abs_self _).trans (h Q))
  rw [eq_div_iff (sub_pos.mpr h').ne'] at hg
  simp only [fieldPrice,one_mul,div_one] at hg
  rw [← hg,abs_of_nonneg (mul_nonneg h₁ (sub_nonneg.mpr h'.le))]
  exact mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h'.le)

theorem pulse_gate_estimate (hz : 0 ≤ z) (hB : 0 ≤ B) (h : ∀ Q, |V.info Q| ≤ B)
    (hD : 0 ≤ D) (hw : W.info P ≤ D) :
    |charges P W (gate V hp) (slots z p)-poissonAverage (charges P W V) z| ≤
      (9*(D+B)*exp z*z+B)*p := by
  let k := slots z p
  have hu := slots_upper hz hp.1
  have hv : z-k*p ≤ p := by linarith only [slots_lower z hp.1]
  have hkp : 0 ≤ (k:ℝ)*p := mul_nonneg (Nat.cast_nonneg _) hp.1.le
  have he := charge_lip P W V h hkp hu
  rw [abs_sub_comm] at he
  apply (abs_sub_le _ (poissonAverage (charges P W V) (k*p)) _).trans
  rw [add_mul]
  apply add_le_add _ (he.trans (mul_le_mul_of_nonneg_left hv hB))
  apply (charge_approx P W V hp hB h k).trans
  rw [mul_assoc _ z p]
  have hk : (k:ℝ)*p^2 ≤ z*p := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu hp.1.le
  have ha := W.info_pos P
  gcongr

theorem uniform_pulse (n : ℕ) [NeZero n] (hz : 0 ≤ z) :
    TendstoUniformly (fun p => (augmented W V n z p).cost) (pulsePrice W V z) (𝓝[>] 0) := by
  obtain ⟨B,hB,h⟩ := bound_exists V
  obtain ⟨D,hD,hw⟩ := bound_exists W
  let K := 9*(D+B)*exp z*z+B
  have ht := (gate_zero.div_const (n:ℝ)).const_mul K
  rw [zero_div,mul_zero] at ht
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [positive_gate,ht.eventually_lt_const hε] with p hp hε'
  intro u
  rw [Real.dist_eq,abs_sub_comm]
  refine lt_of_le_of_lt ?_ hε'
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs : slots z (p/n) = slots (n*z) p := by
    rw [slots,slots,div_div_eq_mul_div,mul_comm z]
  have he := pulse_gate_estimate (state u) W V (local_probability hp n) hz hB h hD
    ((le_abs_self _).trans (hw _))
  rw [hs] at he
  rw [← Side.coord_info,augmented,packet,lowGate,dite_eq_left (local_probability hp n)]
  exact he

end MarkFlow
end Visibility
