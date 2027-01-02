module
public import Visibility.SplitWindow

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

variable {T : Type*} [Fintype T] (J : Side L T) {c s : ℝ}

theorem conditioned_limit (hz : 0 ≤ z) (f : Test (Labels n L)) (v : ℝ) :
    Tendsto (fun p => observed Q (baseData M (augmented S U n z p) sm hu)
      (site H n) n (unpack f) v) (𝓝[>] 0)
        (𝓝 (branch Q (site H n) (site U n) (baseData M S sm hu) f n z v)) := by
  simp only [observed_condition Q _ (site H n),branch_eq]
  exact data_limit M Q sm S U hu hz (admits _)

theorem split_limit (h : Part (site H n) (site U n) (site J n) c)
    (hz : 0 ≤ z) {F : Eval (Labels n L)} (hf : Limited F) :
    Tendsto (fun p => observed Q (baseData M (augmented S U n (z*(1-c)) p) sm hu)
      (site H n) n F (z*c)) (𝓝[>] 0)
        (𝓝 (observed Q (baseData M S sm hu) (site J n) n F z)) := by
  obtain ⟨f,rfl⟩ := package hf
  have he := conditioned_limit M Q sm S H U hu (mul_nonneg hz (sub_nonneg.mpr h.small)) f (z*c)
  rwa [branch_trace _ _ _ _ _ h,trace_eq] at he

theorem split_variance (h : Part (site H n) (site U n) (site J n) c) (hz : 0 ≤ z) :
    Tendsto (fun p => fieldVariance Q (baseData M (augmented S U n (z*(1-c)) p) sm hu)
      (site H n) n (z*c)) (𝓝[>] 0)
        (𝓝 (mixedVariance Q (baseData M S sm hu) (site J n) (site H n) n z)) :=
  (split_limit M Q sm S H U hu J h hz (limited_second (site H n))).sub
    ((split_limit M Q sm S H U hu J h hz (F := (site H n).info)
      (bound_exists (site H n))).pow 2)

theorem split_width (hz : 0 ≤ z) (hc : c ≤ 1) (s : ℝ) :
    Tendsto (fun p => width Q (site H n)
      (baseData M (augmented S U n (z*(1-c)) p) sm hu) n (z*c) (s*c)) (𝓝[>] 0)
        (𝓝 (partialWidth Q (site H n) (site U n) (baseData M S sm hu) n c z s)) := by
  have he := conditioned_limit M Q sm S H U hu (mul_nonneg hz (sub_nonneg.mpr hc))
    (objective (site H n))
  simp only [objective_law] at he
  exact (he (z*c+s*c)).sub (he (z*c-s*c))

end MarkFlow
end Visibility
