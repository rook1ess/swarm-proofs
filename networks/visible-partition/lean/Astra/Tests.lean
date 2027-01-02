module

public import Astra.GraphSlope

@[expose] public section
noncomputable section
namespace Astra.FiniteLaw
variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
  (p : FiniteLaw X) (K : X → FiniteLaw Y)

/-- Expected statistic of the posterior after a channel. -/
def after (F : FiniteLaw X → ℝ) := (p.output K).expect (fun y => F (p.posterior K y))

theorem after_linear (f : X → ℝ) : p.after K (fun r => r.expect f) = p.expect f :=
  p.replica_marginal K f

theorem after_interval {F : FiniteLaw X → ℝ} {l h : ℝ}
    (hF : ∀ r, F r ∈ Set.Icc l h) : p.after K F ∈ Set.Icc l h :=
  (p.output K).expect_interval fun _ => hF _

theorem after_sq (F : FiniteLaw X → ℝ) :
    (p.after K F)^2 ≤ p.after K (fun r => F r ^ 2) :=
  (p.output K).sq_expect_le_expect_sq _

theorem after_change (f : X → ℝ) :
    p.after K (fun r => (r.expect f - p.expect f)^2) =
      p.after K (fun r => r.expect f ^ 2) - p.expect f ^ 2 := by
  unfold after
  simp only [sub_sq,expect_add,expect_sub,expect_mul_right,expect_mul_left,
    expect_const,replica_marginal]
  ring

theorem test_gain (f : X → ℝ) :
    p.expect f ^ 2 ≤ p.after K (fun r => r.expect f ^ 2) := by
  have h := p.after_sq K (fun r => r.expect f)
  rw [after_linear] at h
  exact h

theorem sum_sq_control (f : A → X → ℝ) (select : Y → A) :
    ((p.output K).expect (fun y => (p.posterior K y).expect (f (select y)) -
      p.expect (f (select y))))^2 ≤
      p.after K (fun r => ∑ a, r.expect (f a)^2) - ∑ a, p.expect (f a)^2 := by
  refine ((p.output K).sq_expect_le_expect_sq _).trans ?_
  have h (y) := Finset.single_le_sum (s := Finset.univ) (fun a _ =>
    sq_nonneg ((p.posterior K y).expect (f a) - p.expect (f a))) (Finset.mem_univ (select y))
  refine ((p.output K).expect_mono h).trans_eq ?_
  unfold after
  rw [expect_fintype_sum _ (fun a y => ((p.posterior K y).expect (f a) - p.expect (f a))^2),
    expect_fintype_sum _ (fun a y => (p.posterior K y).expect (f a)^2),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => p.after_change K (f a)

def deterministic [DecidableEq Y] (f : X → Y) (x : X) : FiniteLaw Y where
  weight y := if f x = y then 1 else 0
  nonneg y := by split <;> norm_num
  total := by simp

variable [DecidableEq Y]
omit [Fintype X] in
theorem deterministic_expect (f : X → Y) (x : X) (g : Y → ℝ) :
    (deterministic f x).expect g = g (f x) := by simp [expect,deterministic]

/-- A finite family of tests controls the error of replacing one revealed
    coordinate by an independent draw from its marginal. -/
theorem pin_test (f : X → Y) (g : X → Y → ℝ) :
    (p.expect (fun x => g x (f x)) - p.expect (fun z => p.expect (fun x => g x (f z))))^2 ≤
    p.after (deterministic f) (fun r => ∑ a, r.expect (fun x => g x a)^2) -
      ∑ a, p.expect (fun x => g x a)^2 := by
  have h := p.sum_sq_control (deterministic f) (fun a x => g x a) id
  simp only [id_eq,expect_sub] at h
  rw [p.disintegrate (deterministic f) g,output_expect] at h
  simpa only [deterministic_expect] using h

end Astra.FiniteLaw
