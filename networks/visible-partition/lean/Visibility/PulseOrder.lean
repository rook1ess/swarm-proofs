module
public import Visibility.PulseSeries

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

open MeasureTheory DegreeTest
variable {s t : ℝ} (μ : Law X) (f : C(Msg X,ℝ))


theorem pulse_terms_zero :
    pulseTerms W V μ f 0 = Star.eval f (W.fuse μ) := by
  rw [← pulse_zero W V μ,pulse_average W V μ f le_rfl,DegreeTest.at_zero]

theorem pulse_terms_more (k : ℕ) :
    pulseTerms W V μ f (k+1) = Star.eval f (V.fuse ((program W V k).fuse μ)) := by
  rw [pulseTerms,← Side.append_fuse,Star.eval,Star.eval,
    Side.fuse_eval _ _ f.continuous,Side.fuse_eval _ _ f.continuous]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  rw [state_test,state_test]
  exact ((MarkFlow.advance W V k).condition_eq _ _).symm

theorem pulse_terms_mono (hf : Supported f) (k : ℕ) :
    0 ≤ DegreeTest.step (pulseTerms W V μ f) k := by
  rw [DegreeTest.step,pulse_terms_more]
  exact sub_nonneg.mpr (V.fuse_ge _ f hf)

theorem pulse_order_bound (hf : Supported f) {ν : Law X} (h : Astra.Refines μ ν)
    (hz : 0 ≤ z) :
    exp (-z)*ReplicaMetric.gap (W.fuse ν) (W.fuse μ) f ≤
      ReplicaMetric.gap (pulse W V ν z) (pulse W V μ z) f := by
  have hs := (pulse_series W V ν f hz).sub (pulse_series W V μ f hz)
  have hn (k : ℕ) : 0 ≤ pois z k*pulseTerms W V ν f k-pois z k*pulseTerms W V μ f k :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left ((program W V k).fuse_mono h f hf)
      (pois_nonneg hz _))
  have he := (hs.summable.le_tsum 0 (fun k _ => hn k)).trans_eq hs.tsum_eq
  rw [pulse_terms_zero,pulse_terms_zero,← mul_sub] at he
  have hi : pois z 0 = exp (-z) := by simp [pois]
  rw [hi] at he
  exact he

theorem pulse_order (hz : 0 ≤ z) {μ ν : Law X} (h : Astra.Refines μ ν) :
    Astra.Refines (pulse W V μ z) (pulse W V ν z) := by
  intro F hF
  let f : C(Msg X,ℝ) := ⟨F,hF.1⟩
  exact sub_nonneg.mp ((mul_nonneg (exp_pos _).le
    (Ordered.gap_positive (W.fuse_mono h) f hF)).trans (pulse_order_bound W V μ f hF h hz))

end MarkFlow
end Visibility
