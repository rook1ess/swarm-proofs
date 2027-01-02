module
public import Visibility.ClockDispersion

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


def state (u : Msg X) : FiniteLaw X := ⟨u.val,u.property.1,u.property.2⟩
def report (P : FiniteLaw X) : Msg X := ⟨P.weight,P.nonneg,P.total⟩

theorem state_output (u : Msg X) : (state u).output W.kernel = W.prob u := by
  apply weights_ext
  intro y
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem state_post (u : Msg X) (y : Y) :
    report ((state u).posterior W.kernel y) = W.posterior y u := by
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ (W.weight_pos y u).ne'
  rw [W.bayes]
  change (W.prob u).weight y * ((state u).posterior W.kernel y).weight a = _
  rw [← state_output,FiniteLaw.bayes]
  exact mul_comm _ _

theorem state_test (u : Msg X) (f : Msg X → ℝ) :
    W.test f u = condition W.kernel (fun Q => f (report Q)) (state u) := by
  rw [condition,state_output]
  simp only [state_post]
  rfl

theorem thin_limit (n : ℕ) [NeZero n] :
    Tendsto (fun p : ℝ => p/n) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa only [zero_div] using gate_zero.div_const (n:ℝ),
    positive_gate.mono fun _ hp => (local_probability hp n).1⟩

theorem single_limit (n : ℕ) [NeZero n] (hz : 0 ≤ z) {F : Eval X} (hf : Limited F) :
    Tendsto (fun p => condition (augmented W V n z p).kernel F P) (𝓝[>] 0)
      (𝓝 (poissonAverage (values P W V F) z)) := by
  apply ((activated_limit P W V F hf (slots_limit hz)).comp (thin_limit n)).congr'
  filter_upwards [positive_gate] with p hp
  have he : slots z (p/n) = slots (n*z) p := by
    rw [slots,slots,div_div_eq_mul_div,mul_comm z]
  rw [Function.comp_apply,he,← activated_eq P W V (local_probability hp n),
    augmented,packet,lowGate,dite_eq_left (local_probability hp n)]
  rfl

def pulseTest (z : ℝ) (f : C(Msg X,ℝ)) (u : Msg X) :=
  poissonAverage (values (state u) W V (fun Q => f (report Q))) z

theorem pulse_test_limit (n : ℕ) [NeZero n] (hz : 0 ≤ z) (f : C(Msg X,ℝ)) (u : Msg X) :
    Tendsto (fun p => (augmented W V n z p).test f u) (𝓝[>] 0) (𝓝 (pulseTest W V z f u)) := by
  simp_rw [state_test]
  exact single_limit (state u) W V n hz ⟨_,norm_nonneg f,fun Q =>
    f.norm_coe_le_norm (report Q)⟩

end MarkFlow
end Visibility
