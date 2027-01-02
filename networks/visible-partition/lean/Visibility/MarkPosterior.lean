module
public import Visibility.BitRecovery

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoisyBit
open Pin Real

variable {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y] {n : ℕ}
  {α β u p t ε B : ℝ} {f : L → ℝ}

variable (M : SBM L) (W : Side L Y)

/-- Labels, graph and one additional independent mark per vertex. -/
def joint (t : ℝ) (n : ℕ) :=
  (M.joint n t).bind fun z => (W.column n).kernel z.1

def score (t : ℝ) (n : ℕ) (g : Graph n) (z : Fin n → Y) :=
  (W.column n).score (M.post t g) z

def averageScore (t : ℝ) (n : ℕ) :=
  (M.law n t).expect fun g => (W.column n).info (M.post t g)

theorem observe_marks (F : Graph n → (Fin n → Y) → ℝ) :
    (joint M W t n).expect (fun z => F z.1.2 z.2) =
      (M.law n t).expect fun g =>
      ((M.post t g).output (W.column n).kernel).expect (F g) := by
  unfold joint Model.post Model.joint
  rw [expect_bind,expect_bind]
  simp only [output_expect]
  exact (disintegrate (M.iid n) (M.channel t)
    (fun x g => ((W.column n).kernel x).expect (F g))).symm

theorem score_mean (t : ℝ) (n : ℕ) :
    (joint M W t n).expect (fun z => score M W t n z.1.2 z.2) = averageScore M W t n :=
  observe_marks M W (score M W t n)

def rule (t : ℝ) (n : ℕ) (hB : 0 < B) (hf : ∀ a, |f a| ≤ B)
    (y : Fin n → Y) : Score n :=
  fun g i => ⟨(((M.post t g).posterior (W.column n).kernel y).expect fun x => f (x i))/B,
    abs_le.mp (by
      rw [abs_div,abs_of_pos hB,div_le_one hB]
      exact abs_expect_le _ fun x => hf (x i))⟩

theorem rule_mean (hB : 0 < B) (hf : ∀ a, |f a| ≤ B) (g : Graph n) (y : Fin n → Y) :
    let Q := (M.post t g).posterior (W.column n).kernel y
    ∑ i, (Q.expect fun x => f (x i))^2 =
      B * Q.expect (fun x => signedSum f (rule M W t n hB hf y) (x,g)) := by
  intro Q
  rw [show Q.expect (fun x => signedSum f (rule M W t n hB hf y) (x,g)) =
      ∑ i, (rule M W t n hB hf y g i).val * Q.expect (fun x => f (x i)) by
    simp only [signedSum,expect_sum,expect_mul_left]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = B * (Q.expect (fun x => f (x i)) / B * _)
  field_simp

theorem cost_point (h : Allowed α f) (hB : 0 < B) (hf : ∀ a, |f a| ≤ B) (g : Graph n) :
    let W := test h
    (W.column n).info (M.post t g) ≤ α^2 * B *
      (M.post t g).expect (fun x => ((W.column n).kernel x).expect
        (fun y => signedSum f (rule M W t n hB hf y) (x,g))) := by
  intro A
  have he := Side.tensor_upper (fun i : Fin n => A.atLabel i) (M.post t g)
  apply he.trans
  let F := fun x y => signedSum f (rule M A t n hB hf y) (x,g)
  rw [← disintegrate (M.post t g) (A.column n).kernel F,← expect_mul_left]
  apply expect_mono
  intro y
  let Q := (M.post t g).posterior (A.column n).kernel y
  apply (Finset.sum_le_sum fun i _ => at_cost h Q i).trans_eq
  rw [← Finset.mul_sum,rule_mean M A hB hf g y,mul_assoc]

theorem cost_mean (h : Allowed α f) (hB : 0 < B) (hf : ∀ a, |f a| ≤ B) (t : ℝ) (n : ℕ) :
    let A := test h
    averageScore M A t n ≤ α^2 * B *
      (joint M A t n).expect (fun z => signedSum f (rule M A t n hB hf z.2) z.1) := by
  intro A
  apply (expect_mono _ (fun g => cost_point M (t := t) (n := n) h hB hf g)).trans_eq
  unfold joint Model.joint
  rw [expect_mul_left,expect_bind,expect_bind]
  congr 1
  exact disintegrate (M.iid n) (M.channel t) (fun x g =>
    ((A.column n).kernel x).expect fun y => signedSum f (rule M A t n hB hf y) (x,g))

end NoisyBit
end Visibility
