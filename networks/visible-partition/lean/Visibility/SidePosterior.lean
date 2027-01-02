module
public import Visibility.EmpiricalBP
public import Visibility.SideGraph

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

omit [NeZero n] in
theorem vertex_output (i : Fin n) (P : FiniteLaw (Labels n L)) :
    P.output (W.atLabel i).kernel = W.prob (SBM.vertex i P) := by
  apply weights_ext
  intro y
  change P.expect (fun x => (W.kernel (x i)).weight y) =
    linearTest (fun a => (W.kernel a).weight y) (SBM.vertex i P)
  exact (msg_sum P (labelsAt n i) (fun a => (W.kernel a).weight y)).symm

omit [NeZero n] in
theorem vertex_update (i : Fin n) (P : FiniteLaw (Labels n L)) (y : Y) :
    SBM.vertex i (P.posterior (W.atLabel i).kernel y) = W.posterior y (SBM.vertex i P) := by
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ (W.weight_pos y (SBM.vertex i P)).ne'
  rw [W.bayes]
  change (W.prob (SBM.vertex i P)).weight y *
    (P.posterior (W.atLabel i).kernel y).expect (indic (labelsAt n i) a) =
      _ * P.expect (indic (labelsAt n i) a)
  rw [← W.vertex_output,obs_eval,← expect_mul_left]
  apply expect_congr
  intro x
  change (W.kernel (x i)).weight y * (if x i = a then (1:ℝ) else 0) =
    (W.kernel a).weight y * (if x i = a then (1:ℝ) else 0)
  split <;> simp_all

def kernelTest (f : C(Msg L,ℝ)) : C(Msg L,ℝ) := ⟨W.test f,W.test_cont f.continuous⟩

omit [DecidableEq L] in
theorem test_max (f : C(Msg L,ℝ)) (u : Msg L) : |W.kernelTest f u| ≤ ‖f‖ :=
  (W.prob u).abs_expect_le (f := fun y => f (W.posterior y u)) fun _ => f.norm_coe_le_norm _

omit [DecidableEq L] in
theorem test_lip (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C)
    (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v) (u v : Msg L) :
    |W.kernelTest f u-W.kernelTest f v| ≤ (‖f‖+2*C)*distance₁ u v := by
  change |W.test f u-W.test f v| ≤ _
  rw [test,test,← Finset.sum_sub_distrib]
  have h (y : Y) :
      |W.weight y u * f (W.posterior y u)-W.weight y v * f (W.posterior y v)| ≤
      (‖f‖+2*C)*∑ a, (W.kernel a).weight y * |u.val a-v.val a| := by
    have hh := test_gap f hc (ε := 0) (fun x z => by simpa using hl x z)
      (W.weight y u) _ (W.weight_pos y v).le (W.posterior y u) (W.posterior y v)
    simp only [zero_mul,add_zero,jointGap,W.bayes,← mul_sub,abs_mul,
      abs_of_nonneg ((W.kernel _).nonneg _)] at hh
    exact hh
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun y _ => h y).trans_eq
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [← Finset.sum_mul,FiniteLaw.total,one_mul,distance₁]

end Side
end Visibility
