module
public import Visibility.SinglePulse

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


open MeasureTheory
variable (μ : Law X)

def pulse (z : ℝ) : Law X :=
  ((Ultrafilter.of (𝓝[>] (0:ℝ))).map fun p => (augmented W V 1 z p).fuse μ).lim

theorem pulse_tends (z : ℝ) :
    Tendsto (fun p => (augmented W V 1 z p).fuse μ)
      (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ) (𝓝 (pulse W V μ z)) :=
  (Ultrafilter.map _ _).le_nhds_lim

theorem pulse_integral (n : ℕ) [NeZero n] (hz : 0 ≤ z) (f : C(Msg X,ℝ)) :
    Tendsto (fun p => Star.eval f ((augmented W V n z p).fuse μ)) (𝓝[>] 0)
      (𝓝 (∫ u, pulseTest W V z f u ∂μ.toMeasure)) := by
  simp only [Star.eval,Side.fuse_eval _ _ f.continuous]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact Eventually.of_forall fun _ =>
      (Side.test_cont _ f.continuous).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs];exact Side.test_max _ f u
  · exact integrable_const _
  · exact Eventually.of_forall (pulse_test_limit W V n hz f)

theorem pulse_value (hz : 0 ≤ z) (f : C(Msg X,ℝ)) :
    Star.eval f (pulse W V μ z) = ∫ u, pulseTest W V z f u ∂μ.toMeasure :=
  tendsto_nhds_unique ((Star.eval_cont f).continuousAt.tendsto.comp (pulse_tends W V μ z))
    ((pulse_integral W V μ 1 hz f).mono_left (Ultrafilter.of_le _))

theorem pulse_limit (n : ℕ) [NeZero n] (hz : 0 ≤ z) :
    Tendsto (fun p => (augmented W V n z p).fuse μ) (𝓝[>] 0) (𝓝 (pulse W V μ z)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let F : C(Msg X,ℝ) := ⟨f,f.continuous⟩
  have he := pulse_integral W V μ n hz F
  rw [← pulse_value W V μ hz F] at he
  exact he

theorem pulse_prior {B : SBM X} {ν : Law X} (hm : B.HasPrior ν) (z : ℝ) :
    B.HasPrior (pulse W V ν z) :=
  B.prior_closed.mem_of_tendsto (pulse_tends W V ν z)
    (Eventually.of_forall fun _ => Side.fuse_prior _ hm)

theorem pulse_zero : pulse W V μ 0 = W.fuse μ := by
  apply Star.ext_law
  intro f
  rw [pulse_value W V μ le_rfl f,Star.eval,W.fuse_eval _ f.continuous]
  simp only [pulseTest,DegreeTest.at_zero,first_value,state_test]

end MarkFlow
end Visibility
