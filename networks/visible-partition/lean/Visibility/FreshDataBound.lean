module
public import Visibility.HistoryVariance
public import Visibility.ScoreOsc

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

theorem inhabited (Q : FiniteLaw Y) : Nonempty Y := by
  by_contra! he
  have h := Q.total
  simp at h

theorem fresh_product (h : ∀ x y, |V.direct x y| ≤ B) (x : X) (k : ℕ) :
    var ((copies V k).kernel x) ((copies V k).score P) ≤ k*(2*B)^2 := by
  classical
  have : Nonempty Z := inhabited V.base
  have he : Osc ((copies V k).score P) (fun _ => 2*B) := by
    intro z i a b
    apply (copies V k).score_stable
    intro s
    exact prod_score (fun _ : Fin k => V.kernel s) (fun _ => V.base)
      (fun _ => V.positive s) (fun _ => V.full) (fun _ => h s) z i a b
  apply (variance_coarse (fun _ : Fin k => V.kernel x) he).trans_eq
  simp

theorem fresh_bound (h : ∀ x y, |V.direct x y| ≤ B) (k : ℕ) :
    freshVariance P W (copies V k) ≤ k*(2*B)^2 := by
  apply le_trans _ (P.expect_const _).le
  apply expect_mono
  intro x
  apply le_trans _ ((W.kernel x).expect_const _).le
  exact expect_mono _ fun y => fresh_product (P.posterior W.kernel y) V h x k

def increment (k : ℕ) (yz : Y × (Fin k → Z)) := response P W (copies V k) yz.1 yz.2

theorem block_mean (k : ℕ) :
    (P.output (later W V k).kernel).expect (increment P W V k) = bill P W V k := by
  rw [expect,Fintype.sum_prod_type,bill,condition,expect]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Side.score_mean,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [later,Side.split_output,mul_assoc];rfl

theorem block_variance (k : ℕ) :
    var (P.output (later W V k).kernel) (increment P W V k) = costVariance P W V k := by
  rw [variance_square,block_mean,expect,Fintype.sum_prod_type,costVariance,costMoment,condition,expect]
  apply Finset.sum_congr rfl
  intro y _
  rw [blockLoss,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [later,Side.split_output,mul_assoc];rfl

end MarkFlow
end Visibility
