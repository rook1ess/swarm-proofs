module

public import Astra.ForecastVariance

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Direction Signal Binary
namespace Signal
variable {X Y Z U : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    (B : Signal X U) (A : Signal X Z) (p : FiniteLaw X) (R : Signal X Y)

def SamePost := ∀ F : FiniteLaw X → ℝ, p.after B.send F = p.after A.send F

theorem SamePost.increment {B : Signal X U} {A : Signal X Z}
    (h : SamePost B A p) (R : Signal X Y) : B.incrementVar R p = A.incrementVar R p := by
  change p.after B.send (fun r => (R.cost r-p.after B.send R.cost)^2) =
    p.after A.send (fun r => (R.cost r-p.after A.send R.cost)^2)
  rw [h,h R.cost]

theorem SamePost.log {B : Signal X U} {A : Signal X Z}
    (h : SamePost B A p) (R : Signal X Y) : B.logVar R p = A.logVar R p := by
  have he := B.shift_logVar R p 0
  rw [h,h R.cost,shift_logVar] at he
  exact (add_right_cancel he).symm

theorem SamePost.future {B : Signal X U} {A : Signal X Z}
    (h : SamePost B A p) (R : Signal X Y) (k : ℕ) :
    B.future p R k = A.future p R k := by
  rw [Signal.future,Signal.future,after_both,after_both,h]

end Signal

namespace Sym
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype Y] (S : Sym L)
    {n : ℕ} [NeZero n] (B : Signal (Labels n L) Y) {Z : Type} [Fintype Z]
    {t m : ℝ} (s : Small (t/n) S.upper)

def graphBatch (j : ℕ) := (S.data B s).both ((noisy S n).copies j)

theorem graphBatch_eq (j : ℕ) :
    SamePost (S.graphBatch B s (j+1)) ((S.data (S.padded B j) s).both (noisy S n))
      (S.model.iid n) := by
  intro F
  unfold graphBatch padded data
  rw [after_both,after_both (both _ (S.graphSignal s)) (noisy S n),after_swap]
  simp only [after_both,copies_after,after_comm _ (noisy S n).send ((noisy S n).copies j).send]

theorem graphBatch_append (j k : ℕ) :
    SamePost ((S.graphBatch B s j).both ((noisy S n).copies k))
      (S.graphBatch B s (j+k)) (S.model.iid n) := by
  intro F
  simp only [graphBatch,after_both,copies_add]

theorem graphBatch_var (h : MarkBudget S B m) (D : Direction L Z) (j k : ℕ) :
    (S.graphBatch B s (j+1)).logVar ((D.mark S n).copies k) (S.model.iid n) ≤
    S.sensitivityCap n t (m+j) k (S.noiseSlope B s (j+(k+2)) - S.noiseSlope B s j) := by
  rw [(S.graphBatch_eq B s j).log,← noise_gain]
  exact S.increment_variance _ s (h.both (MarkBudget.marks (noisyLabel L) j)) D k

def predictionVariance (D : Direction L Z) (j : ℕ) :=
  (S.graphBatch B s j).incrementVar (D.mark S n) (S.model.iid n)

theorem prediction_identity (D : Direction L Z) (j : ℕ) :
    let A := S.graphBatch B s j
    let P := S.model.iid n
    S.predictionVariance B s D j =
      P.after A.send (fun r => (S.coupling (empirical r) D.law -
        S.coupling (avgBelief P A.send) D.law)^2) := by
  intro A P
  rw [predictionVariance,incrementVar,D.after_mark]
  simp only [D.mark_cost]; rfl

theorem prediction_control (h : MarkBudget S B m) (D : Direction L Z) (j k : ℕ) :
    let g := S.noiseSlope B s
    let V (i : ℕ) := S.sensitivityCap n t (m+i) k (g (i+(k+2))-g i)
    (k:ℝ)^2*S.predictionVariance B s D (j+k+1) ≤ V (j+k) + 2*V j +
      2*(k*(2*S.width)^2) + 3*(k*(g (j+1+(k+k))-g (j+1)))^2 := by
  intro g V
  let P := S.model.iid n
  have hv r x := (D.mark_stable (n := n) S).noise _ ((D.mark S n).log_controlled r) x
  have hh := (S.graphBatch B s (j+1)).forecast_variance P (D.mark_garbled S n) hv k
  dsimp only at hh
  have he := S.graphBatch_append B s (j+1) k
  rw [show j+1+k=j+k+1 by omega] at he
  rw [he.increment,he.log] at hh
  unfold graphBatch at hh
  rw [← future_add,← future_add] at hh
  rw [Nat.add_zero] at hh
  apply hh.trans
  exact add_le_add (add_le_add (add_le_add (S.graphBatch_var B s h D _ _)
    (mul_le_mul_of_nonneg_left (S.graphBatch_var B s h D _ _) (by norm_num))) le_rfl) le_rfl

end Sym
end Astra
