module
public import Visibility.PulseOrder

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


open ReplicaMetric

theorem first_gain :
    DegreeTest.step (pulseTerms W V μ f) 0 = gap (V.fuse (W.fuse μ)) (W.fuse μ) f := by
  rw [DegreeTest.step,pulse_terms_more,pulse_terms_zero]
  have hv : (program W V 0).fuse μ = W.fuse μ :=
    Star.ext_law (pulse_terms_zero W V μ)
  rw [hv]
  rfl

theorem pulse_rate_lower (hf : Supported f) (hz : 0 ≤ z) :
    exp (-z)*gap (V.fuse (W.fuse μ)) (W.fuse μ) f ≤
      poissonAverage (DegreeTest.step (pulseTerms W V μ f)) z := by
  have hs := (pulse_growth W V μ f).difference.has_sum z
  have he := (hs.summable.le_tsum 0 (fun k _ =>
    mul_nonneg (pois_nonneg hz k) (pulse_terms_mono W V μ f hf k))).trans_eq hs.tsum_eq
  rwa [first_gain,show pois z 0 = exp (-z) by simp [pois]] at he

theorem pulse_gain (hf : Supported f) (hs : 0 ≤ s) (ht : s ≤ t) :
    (t-s)*exp (-t)*gap (V.fuse (W.fuse μ)) (W.fuse μ) f ≤
      gap (pulse W V μ t) (pulse W V μ s) f := by
  change _ ≤ Star.eval f (pulse W V μ t)-Star.eval f (pulse W V μ s)
  rw [pulse_average W V μ f (hs.trans ht),pulse_average W V μ f hs]
  rcases ht.eq_or_lt with he|he
  · subst t; simp
  obtain ⟨a,ha,he'⟩ := (pulse_growth W V μ f).secant he
  rw [he',mul_assoc,mul_comm _ (t-s)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr he.le)
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg ha.2.le))
    (Ordered.gap_positive (V.fuse_ge _) _ hf)).trans (pulse_rate_lower W V μ f hf (hs.trans ha.1.le))

theorem pulse_time (hs : 0 ≤ s) (ht : s ≤ t) :
    Astra.Refines (pulse W V μ s) (pulse W V μ t) := by
  intro g hg
  let f : C(Msg X,ℝ) := ⟨g,hg.1⟩
  exact sub_nonneg.mp ((mul_nonneg
    (mul_nonneg (sub_nonneg.mpr ht) (exp_pos _).le)
    (Ordered.gap_positive (V.fuse_ge (W.fuse μ)) f hg)).trans (pulse_gain W V μ f hg hs ht))

end MarkFlow
end Visibility
