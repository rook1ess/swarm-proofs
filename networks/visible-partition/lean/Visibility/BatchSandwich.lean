module
public import Visibility.OneSidedScores

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

def later (k : ℕ) := W.append (copies V k)

def fieldMean := condition W.kernel V.info P
def bill (k : ℕ) := condition W.kernel (copies V k).info P
def costMoment (k : ℕ) (c : ℝ) :=
  condition W.kernel (fun Q => blockLoss Q V k c) P

def costVariance (k : ℕ) := costMoment P W V k (bill P W V k)
def probeRisk (m : ℝ) := condition W.kernel (fun Q => (V.info Q - m)^2) P

theorem halves (a c m : ℝ) :
    a^2*(c-m)^2 = (max (a*c-a*m) 0)^2 + (max (a*m-a*c) 0)^2 := by
  rcases le_total (a*c) (a*m) with he|he
  · rw [max_eq_right (sub_nonpos.mpr he),max_eq_left (sub_nonneg.mpr he)];ring
  · rw [max_eq_left (sub_nonneg.mpr he),max_eq_right (sub_nonpos.mpr he)];ring

theorem sandwich_loss (h : ∀ x y, |V.direct x y| ≤ B) (k : ℕ) (m : ℝ) :
    (k:ℝ)^2*probeRisk P (later W V k) V m ≤
      costMoment P (later W V k) V k (k*m) +
        (2*costMoment P W V k (k*m)+2*(k*B^2)) := by
  have h₁ := expect_mono (P.output (later W V k).kernel) (fun y =>
    forward_loss (P.posterior (later W V k).kernel y) V k (k*m))
  have h₂ := expect_mono (P.output W.kernel) (fun y =>
    backward_loss (P.posterior W.kernel y) V h k (k*m))
  rw [expect_add,expect_mul_left,expect_const] at h₂
  rw [probeRisk,condition,← expect_mul_left]
  simp only [halves,expect_add]
  apply add_le_add h₁
  change condition (W.append (copies V k)).kernel (fun Q => (max (k*m-k*V.info Q) 0)^2) P ≤ _
  rw [Side.append_condition]
  exact h₂

theorem centered_cost (k : ℕ) (c : ℝ) :
    costMoment P W V k c = costVariance P W V k + (bill P W V k-c)^2 := by
  let m := bill P W V k
  have he (x : ℝ) : (x-c)^2 = (x-m)^2 + (2*(m-c)*x+(c^2-m^2)) := by ring
  unfold costVariance costMoment blockLoss condition
  simp only [he,expect_add,expect_mul_left,expect_const,Side.score_mean]
  change _ = _ + ((m-m)^2+_)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
  rfl

end MarkFlow
end Visibility
