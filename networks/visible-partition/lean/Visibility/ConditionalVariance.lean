module
public import Visibility.ProbeVarianceSandwich

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

def var (P : FiniteLaw X) (f : X → ℝ) := P.covariance f f

theorem variance_square (f : X → ℝ) : var P f = P.expect fun x => (f x-P.expect f)^2 := by
  rw [var,covariance_centered];simp only [sq]

theorem variance_nonneg (f : X → ℝ) : 0 ≤ var P f := P.covariance_self_nonneg _

theorem projection_bound (Q : FiniteLaw Y) (f : X × Y → ℝ) :
    var P (fun x => Q.expect (fun y => f (x,y))) ≤
    Q.expect (fun y => var P (fun x => f (x,y))) := by
  simp_rw [variance_square]
  rw [swap_expect P Q]
  conv_rhs => rw [swap_expect Q P]
  apply expect_mono
  intro x
  rw [← expect_sub]
  exact sq_expect_le_expect_sq _ _

theorem product_bound (Q : FiniteLaw Y) (f : X × Y → ℝ) :
    var (P.bind fun _ => Q) f ≤
    P.expect (fun x => var Q (fun y => f (x,y))) +
    Q.expect (fun y => var P (fun x => f (x,y))) := by
  rw [var,variance_bind]
  exact add_le_add le_rfl (projection_bound P Q f)

theorem total_variance (f : Y → ℝ) :
    var (P.output W.kernel) f =
    P.expect (fun x => var (W.kernel x) f) + var P (fun x => (W.kernel x).expect f) := by
  have he : var (P.output W.kernel) f = var (P.bind W.kernel) (fun z => f z.2) := by
    simp only [var,covariance,output_expect,expect_bind]
  rw [he,var,variance_bind];rfl

def response (y : Y) (z : Z) := V.score (P.posterior W.kernel y) z
def historyVariance :=
  P.expect fun x => (V.kernel x).expect fun z => var (W.kernel x) (fun y => response P W V y z)

def freshVariance :=
  P.expect fun x => (W.kernel x).expect fun y => var (V.kernel x) (response P W V y)

def inputVariance (f : Y → ℝ) := P.expect (fun x => var (W.kernel x) f)

theorem response_split :
    inputVariance P (W.append V) (fun yz => response P W V yz.1 yz.2) ≤
    freshVariance P W V + historyVariance P W V := by
  rw [freshVariance,historyVariance,← expect_add]
  exact expect_mono _ fun x => product_bound (W.kernel x) (V.kernel x)
    (fun yz => response P W V yz.1 yz.2)

end MarkFlow
end Visibility
