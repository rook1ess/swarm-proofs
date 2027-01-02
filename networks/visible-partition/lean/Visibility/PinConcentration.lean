module
public import Visibility.PinStep

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X I A : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
    (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X)

def precision (P : FiniteLaw X) :=
  p.expect fun j => ∑ b, (P.expect (indic (V j) b))^2

def dependence (P : FiniteLaw X) :=
  p.expect fun i => p.expect fun j =>
    ∑ b, ∑ a, P.covariance (indic (V i) a) (indic (V j) b) ^ 2

theorem precision_nonneg : 0 ≤ precision p V P :=
  expect_nonneg _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem precision_le : precision p V P ≤ 1 := by
  apply le_trans _ (p.expect_const _).le
  apply expect_mono
  intro j
  apply le_trans _ (marginal P (V j)).total.le
  exact Finset.sum_le_sum fun b _ =>
    pow_le_of_le_one ((marginal P (V j)).nonneg b) (weight_le (marginal P (V j)) b) (by norm_num)

theorem dependence_nonneg : 0 ≤ dependence p V P :=
  expect_nonneg _ fun _ => expect_nonneg _ fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem one_reveal :
    dependence p V P ≤ next p V (precision p V) P - precision p V P := by
  unfold next dependence
  conv_rhs => rhs; rw [← p.expect_const (precision p V P)]
  rw [← expect_sub]
  apply expect_mono
  intro i
  unfold precision
  rw [swap_expect,← expect_sub]
  apply expect_mono
  intro j
  rw [expect_fintype_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun b _ => cov_bound P (V i) _

theorem telescope (m : ℕ) :
    (∑ k ∈ Finset.range m, steps p V k (dependence p V) P) ≤
      steps p V m (precision p V) P - precision p V P := by
  have h (k : ℕ) := step_le p V
    (show dependence p V ≤ fun Q => next p V (precision p V) Q - precision p V Q
      from one_reveal p V) k P
  simp only [step_sub,← last] at h
  have hs := Finset.sum_le_sum (s := Finset.range m) fun k _ => h k
  rw [Finset.sum_range_sub (fun k => steps p V k (precision p V) P)] at hs
  exact hs

/-- Draw K uniformly from 0,...,m-1 and condition K times on the observed label
of an independent random index. The summed squared pairwise defect is at most 1/m. -/
def randomPins (m : ℕ) (F : Eval X) (P : FiniteLaw X) :=
  (∑ k ∈ Finset.range m, steps p V k F P) / m

theorem pinning_bound (m : ℕ) :
    randomPins p V m (dependence p V) P ≤ 1 / m := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := step_le p V (show precision p V ≤ fun _ => 1 from precision_le p V) m P
  rw [step_const] at h
  exact (telescope p V P m).trans ((sub_le_self _ (precision_nonneg p V P)).trans h)

theorem step_mul (m : ℕ) (a : ℝ) (F : Eval X) :
    steps p V m (fun Q => a * F Q) = fun Q => a * steps p V m F Q := by
  induction m with
  | zero => rfl
  | succ k ih => funext Q; simp only [succ,ih,next,expect_mul_left]

theorem step_add (m : ℕ) (F G : Eval X) :
    steps p V m (fun Q => F Q + G Q) = fun Q => steps p V m F Q + steps p V m G Q := by
  induction m with
  | zero => rfl
  | succ k ih => funext Q; simp only [succ,ih,next,expect_add]

theorem step_jensen (m : ℕ) (F : Eval X) :
    (steps p V m F P)^2 ≤ steps p V m (fun Q => F Q ^ 2) P := by
  induction m generalizing P with
  | zero => exact le_rfl
  | succ m ih =>
    rw [succ,succ,next,next]
    apply (sq_expect_le_expect_sq _ _).trans
    refine expect_mono _ fun i => ?_
    apply (sq_expect_le_expect_sq _ _).trans
    exact expect_mono _ fun a => ih _

theorem pins_mono (m : ℕ) {F G : Eval X} (h : F ≤ G) :
    randomPins p V m F P ≤ randomPins p V m G P :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => step_le p V h k P) (by positivity)

theorem pins_const (m : ℕ) (hm : 0 < m) (a : ℝ) :
    randomPins p V m (fun _ => a) P = a := by
  simp only [randomPins,step_const,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hh := Nat.cast_pos (α := ℝ) |>.mpr hm
  field_simp

theorem pins_mul (m : ℕ) (a : ℝ) (F : Eval X) :
    randomPins p V m (fun Q => a * F Q) P = a * randomPins p V m F P := by
  simp only [randomPins,step_mul,← Finset.mul_sum,mul_div_assoc]

theorem pins_jensen (m : ℕ) (F : Eval X) :
    (randomPins p V m F P)^2 ≤ randomPins p V m (fun Q => F Q ^ 2) P := by
  by_cases hm : m = 0
  · subst m; simp [randomPins]
  have : NeZero m := ⟨hm⟩
  have eq (G : Eval X) : randomPins p V m G P =
      (uniform (Fin m)).expect fun k => steps p V k.val G P := by
    rw [expect_uniform,Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun k => steps p V k G P)]
    rfl
  rw [eq,eq]
  exact (sq_expect_le_expect_sq _ _).trans (expect_mono _ fun i => step_jensen p V P _ _)

end Pin
end Visibility
