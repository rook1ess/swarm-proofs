module
public import Visibility.ClockCharges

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


variable {a u R : ℝ} {F J : ℝ → Eval X}

theorem observed_test_deriv (ha : 0 ≤ a) (hz : 0 ≤ z)
    (ht : u ∈ Set.Ioo (0:ℝ) R) (hF : ∀ v ∈ Set.Ioo (0:ℝ) R, Limited (F v))
    (h : ∀ v ∈ Set.Ioo (0:ℝ) R, ∀ Q, HasDerivAt (fun w => F w Q) (J v Q) v)
    (hC : 0 ≤ C) (hb : ∀ v ∈ Set.Ioo (0:ℝ) R, ∀ Q, |J v Q| ≤ C) :
    HasDerivAt (fun w => observed P W V a (F w) z) (observed P W V a (J u) z) u := by
  let f := fun k w => pois (a*z) k*values P W V (F w) k
  let g := fun k w => pois (a*z) k*values P W V (J w) k
  have hf (k) (v) (hv : v ∈ Set.Ioo (0:ℝ) R) : HasDerivAt (f k) (g k v) v := by
    apply HasDerivAt.const_mul
    exact expect_deriv _ fun _ => h v hv _
  have hg (k) (v) (hv : v ∈ Set.Ioo (0:ℝ) R) : ‖g k v‖ ≤ pois (a*z) k * C := by
    unfold g
    rw [Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (pois_nonneg (mul_nonneg ha hz) k)]
    exact mul_le_mul_of_nonneg_left (abs_expect_le _ fun _ => hb v hv _)
      (pois_nonneg (mul_nonneg ha hz) _)
  have he := hasDerivAt_tsum_of_isPreconnected ((pois_total (a*z)).mul_right C).summable
    isOpen_Ioo (convex_Ioo 0 R).isPreconnected (g := f) (g' := g) hf hg ht
    (sum_values P W V (hF u ht) a z).summable ht
  have hu : HasSum (fun k => g k u) _ := sum_values P W V ⟨_,hC,hb u ht⟩ a z
  rw [hu.tsum_eq] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with w hw
  exact (sum_values P W V (hF w hw) a z).tsum_eq.symm

theorem observed_div (a z c : ℝ) {F : Eval X} (hF : Limited F) :
    observed P W V a (fun Q => F Q/c) z = observed P W V a F z/c := by
  obtain ⟨D,hD,h⟩ := hF
  have hv : Limited (fun Q => F Q/c) := ⟨D/|c|,by positivity,fun Q => by
    rw [abs_div]; exact div_le_div_of_nonneg_right (h Q) (abs_nonneg _)⟩
  have he := sum_values P W V hv a z
  have hh := (sum_values P W V (F := F) ⟨D,hD,h⟩ a z).div_const c
  simp only [values,condition,expect_div,← mul_div_assoc] at he
  exact he.unique hh

end MarkFlow
end Visibility
