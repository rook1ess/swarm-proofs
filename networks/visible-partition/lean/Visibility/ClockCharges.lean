module
public import Visibility.ClockSlope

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


theorem charge_series (y : ℝ) :
    HasSum (fun k => pois y k*charges P W V k) (poissonAverage (charges P W V) y) := by
  obtain ⟨R,hR,h⟩ := bound_exists V
  have hg : DegreeTest.Growth (charges P W V) (W.info P+R) := by
    intro k
    apply (charge_limit P W V hR h k).trans
    apply mul_le_mul_of_nonneg_left _ (add_nonneg (W.info_pos P) hR)
    exact_mod_cast Nat.succ_le_of_lt (@Nat.lt_two_pow_self k)
  exact hg.has_sum _

variable {J : Type*} [Fintype J] (G : Side X J)

theorem charge_extra (k : ℕ) :
    charges P (G.append W) V k = charges P W V k + values P W V G.info k := by
  let R := Side.tensor fun _ : Fin k => V
  have he : (program (G.append W) V k).Iso ((program W V k).append G) :=
    (Side.Iso.assoc G W R).trans (Side.Iso.comm _ _)
  rw [charges,he.info_eq,Side.append_info]
  rfl

theorem field_extra (a z : ℝ) :
    fieldPrice P (G.append W) V a z = fieldPrice P W V a z + observed P W V a G.info z/a := by
  rw [fieldPrice,fieldPrice,← add_div]
  have he := charge_series P (G.append W) V (a*z)
  simp only [charge_extra,mul_add] at he
  exact congrArg (fun x : ℝ => x/a)
    (he.unique ((charge_series P W V _).add (sum_values P W V (bound_exists G) a z)))

def priceGraph (n : ℕ) [NeZero n] (t z : ℝ) :=
  fieldPrice (M.iid n) (S.column n) (site H n) n z +
    observed (M.iid n) (S.column n) (site H n) n (M.rawD t) z/n

theorem priceGraph_eq (z : ℝ) :
    priceGraph M S H n t z = fieldPrice (M.iid n) (baseData M S sm hu) (site H n) n z := by
  rw [baseData,field_extra,M.network_info]
  rfl

theorem priceGraph_deriv (z : ℝ) :
    HasDerivAt (priceGraph M S H n t)
      (observed (M.iid n) (baseData M S sm hu) (site H n) n (site H n).info z) z := by
  rw [show priceGraph M S H n t = fieldPrice (M.iid n) (baseData M S sm hu) (site H n) n
    from funext (priceGraph_eq M sm S H hu)]
  exact field_deriv _ _ _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) z

end MarkFlow
end Visibility
