module
public import Visibility.InteriorCarrier
public import Visibility.IntegerRay

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {w v : Msg L} {S : Set (Msg L)} {g : L → ℝ}


def normal (w : Msg L) (g : L → ℝ) := ∑ i, w.val i * exp (g i)

theorem normal_pos (w : Msg L) (g : L → ℝ) : 0 < normal w g := by
  obtain ⟨j,hj⟩ := SBM.some_pos w
  exact Finset.sum_pos' (fun i _ => mul_nonneg (w.property.1 i) (exp_pos _).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (exp_pos _)⟩

def turn (w : Msg L) (g : L → ℝ) : Msg L :=
  ⟨fun i => w.val i * exp (g i) / normal w g,
    fun i => div_nonneg (mul_nonneg (w.property.1 i) (exp_pos _).le) (normal_pos _ _).le,
    by rw [← Finset.sum_div];exact div_self (normal_pos _ _).ne'⟩

theorem turn_cont (g : L → ℝ) : Continuous (fun w : Msg L => turn w g) := by
  have h : Continuous (fun w : Msg L => normal w g) :=
    continuous_finsetSum _ fun i _ => (coord_cont i).mul continuous_const
  exact Continuous.subtype_mk (continuous_pi fun i =>
    ((coord_cont i).mul continuous_const).div h (fun w => (normal_pos _ _).ne')) _

theorem turn_interior (hw : Interior w) (g : L → ℝ) : Interior (turn w g) :=
  fun i => div_pos (mul_pos (hw i) (exp_pos _)) (normal_pos _ _)

theorem turn_zero (w : Msg L) : turn w 0 = w := by
  apply Subtype.ext
  funext i
  simp [turn,normal,w.property.2]

theorem turn_turn (w : Msg L) (g h : L → ℝ) :
    turn (turn w g) h = turn w (g+h) := by
  have hn : normal (turn w g) h = normal w (g+h)/normal w g := by
    rw [normal,normal,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      change w.val i * exp (g i) / _ * _ = _
      rw [Pi.add_apply,exp_add,div_mul_eq_mul_div,mul_assoc]
  apply Subtype.ext
  funext i
  change w.val i * exp (g i) / _ * _ / normal (turn w g) h = _ / normal w (g+h)
  rw [hn,Pi.add_apply,exp_add,div_mul_eq_mul_div,mul_assoc,div_div_div_cancel_right₀
    (normal_pos w g).ne']

def logField (v : Msg L) (i : L) := log (M.field i v)

theorem logField_cont : Continuous (logField M) :=
  continuous_pi fun i => (M.field_cont i).log fun u => (M.field_pos i u).ne'

theorem turn_field (w v : Msg L) : turn w (logField M v) = attach M w v := by
  apply Subtype.ext
  funext i
  simp [turn,normal,logField,exp_log (M.field_pos _ _),attach,SBM.link]

end Leaf
end Visibility
