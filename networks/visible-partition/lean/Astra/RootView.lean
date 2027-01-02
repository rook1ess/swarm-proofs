module

public import Astra.SiteMovement

@[expose] public section
noncomputable section
namespace Astra
open Function FiniteLaw

namespace FiniteLaw
variable {X Y : Type} [Fintype X] [Fintype Y] (p : FiniteLaw X) (K : X → FiniteLaw Y)

theorem weighted_bayes (y : Y) (f : X → ℝ) :
    (p.output K).weight y * (p.posterior K y).expect f =
    p.expect (fun x => (K x).weight y*f x) := by
  simp only [expect,Finset.mul_sum,← mul_assoc,bayes]

theorem after_le {G : FiniteLaw X → ℝ} {c : ℝ} (h : ∀ y, (p.output K).weight y ≠ 0 →
    G (p.posterior K y) ≤ c) : p.after K G ≤ c := by
  apply le_trans _ ((p.output K).expect_const c).le
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : (p.output K).weight y = 0
  · rw [hy,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h y hy) ((p.output K).nonneg _)

end FiniteLaw

variable {L Y : Type} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype Y]
    {n : ℕ} (i : Fin n) (p : FiniteLaw (Labels n L)) (K : Labels n L → FiniteLaw Y)
    (Q : L → Labels n L → FiniteLaw Y)

/-- A root sampled after the old labels, overwriting the vacant coordinate i. -/
def RootView := ∀ y (f : Labels n L → ℝ),
  p.expect (fun x => (K x).weight y*f x) =
  (uniform L).expect (fun a => p.expect (fun x => (Q a x).weight y*f (update x i a)))

def rootObs (a : L) := p.output (Q a)
def restObs (x : Labels n L) := (uniform L).output fun a => Q a x

namespace RootView
variable {i p K Q} (h : RootView i p K Q)
include h

omit [DecidableEq L] in
theorem root_output : p.output K = (uniform L).output (rootObs p Q) := by
  apply ext_weight
  intro y
  simpa only [mul_one] using! h y (fun _ => 1)

omit [DecidableEq L] in
theorem rest_output : p.output K = p.output (restObs Q) := by
  rw [h.root_output]
  exact ext_weight fun y => swap_expect (uniform L) p (fun a x => (Q a x).weight y)

theorem root_belief (y : Y) (hy : (p.output K).weight y ≠ 0) :
    siteBelief (p.posterior K y) i = ((uniform L).posterior (rootObs p Q) y).message := by
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ hy
  let f (x : Labels n L) := if x i=a then (1:ℝ) else 0
  change _*(p.posterior K y).expect f = _*((uniform L).posterior (rootObs p Q) y).weight a
  rw [weighted_bayes,h y f,h.root_output,bayes]
  simp only [f,update_self,expect_mul_right]
  unfold expect
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte,mul_one]; rfl
  · intro b _ hb; simp [hb]
  · simp

theorem root_pay (f : Msg L → ℝ) :
    p.after K (fun r => f (siteBelief r i)) = (uniform L).readPay (rootObs p Q) f := by
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : (p.output K).weight y = 0
  · rw [← h.root_output,hy,zero_mul,zero_mul]
  simp only [h.root_belief y hy,h.root_output]

theorem rest_belief (y : Y) (hy : (p.output K).weight y ≠ 0) {j : Fin n} (hj : j ≠ i) :
    siteBelief (p.posterior K y) j = siteBelief (p.posterior (restObs Q) y) j := by
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ hy
  let f (x : Labels n L) := if x j=a then (1:ℝ) else 0
  change _*(p.posterior K y).expect f = _*(p.posterior (restObs Q) y).expect f
  rw [weighted_bayes,h y f,h.rest_output,weighted_bayes,swap_expect (uniform L) p]
  apply p.expect_congr
  intro x
  simp only [f,update_of_ne hj,expect_mul_right]
  rfl

end RootView
end Astra
