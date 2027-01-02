module
public import Visibility.PinSecant
public import Visibility.SpectralVisibility

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace Pin
variable {X I L : Type*} [Fintype X] [Fintype I] [Fintype L] [DecidableEq L]
    (p : FiniteLaw I) (V : I → X → L) (P : FiniteLaw X)

def message (v : X → L) : Msg L :=
  ⟨(marginal P v).weight,(marginal P v).nonneg,(marginal P v).total⟩

def empirical : Law L :=
  pooled p fun i => ⟨Measure.dirac (message P (V i)),inferInstance⟩

theorem empirical_eval {g : Msg L → ℝ} (hg : Continuous g) :
    ∫ v, g v ∂(empirical p V P).toMeasure = p.expect fun i => g (message P (V i)) := by
  apply Eq.trans (pooled_eval p (fun i => ⟨Measure.dirac (message P (V i)),inferInstance⟩) hg)
  exact expect_congr _ fun _ => integral_dirac _ _

theorem msg_sum (v : X → L) (f : L → ℝ) :
    linearTest f (message P v) = P.expect fun x => f (v x) := by
  rw [← marginal_eval]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem empirical_energy (f : L → ℝ) :
    energy f (empirical p V P) = advantage p V f P := by
  rw [energy,empirical_eval _ _ _ (g := fun u => (linearTest f u)^2) ((linear_cont f).pow 2)]
  exact expect_congr _ fun _ => congrArg (· ^ 2) (msg_sum _ _ _)

variable (M : SBM L)

theorem product_link (v u : X → L) :
    M.link (message P v) (message P u) = P.expect fun x =>
      P.expect (fun y => M.kernel (v x) (u y)) := by
  rw [← M.link_linear,msg_sum]
  exact expect_congr _ fun _ => msg_sum _ _ _

theorem empirical_H :
    M.H (empirical p V P) = (p.expect fun i => p.expect fun j =>
      Λ (M.link (message P (V i)) (message P (V j))))/2 := by
  rw [M.H_coupling,SBM.coupling,empirical_eval _ _ _ (M.probe_cont _)]
  apply congrArg (· / (2:ℝ))
  exact expect_congr _ fun i => empirical_eval _ _ _ (M.log_link_cont _)

def rawPair (v u : X → L) := P.expect fun x => M.kernel (v x) (u x)

theorem pair_error (v u : X → L) :
    rawPair P M v u - M.link (message P v) (message P u) =
      ∑ b, ∑ a, M.kernel a b * P.covariance (indic v a) (indic u b) := by
  have he (x y : X) : M.kernel (v x) (u y) =
      ∑ b, ∑ a, M.kernel a b * (indic v a x * indic u b y) := by simp [indic]
  rw [rawPair,product_link]
  simp only [he,expect_fintype_sum,expect_mul_left,expect_mul_right,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [covariance]; ring

def infoPairs := (p.expect fun i => p.expect fun j => Λ (rawPair P M (V i) (V j))) / 2

theorem empirical_error {b d : ℝ} (hd : 0 < d) (hb : 1 ≤ b)
    (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) :
    |infoPairs p V P M - M.H (empirical p V P)| ≤
      GraphKL.width d b * b / 2 * defect p V P := by
  have hl (v u : X → L) : M.link (message P v) (message P u) ∈ Set.Icc (d/2) (2*b) := by
    rw [product_link]
    apply GraphKL.mean_range P hd hb
    intro x
    exact ⟨(P.expect_const _).symm.le.trans (expect_mono _ fun _ => (hw _ _).1),
      (expect_mono _ fun _ => (hw _ _).2).trans_eq (P.expect_const _)⟩
  have h (i j) : |Λ (rawPair P M (V i) (V j)) -
      Λ (M.link (message P (V i)) (message P (V j)))| ≤ GraphKL.width d b * b *
      (∑ c, ∑ a, |P.covariance (indic (V i) a) (indic (V j) c)|) := by
    apply (GraphKL.lambda_lip hd hb (GraphKL.mean_range P hd hb (fun x => hw (V i x) (V j x)))
      (hl (V i) (V j))).trans
    have he := pair_error P M (V i) (V j)
    unfold rawPair at he
    rw [he,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (GraphKL.width_pos hd (zero_lt_one.trans_le hb)).le
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [abs_mul,abs_of_pos (M.positive _ _)]
    exact mul_le_mul_of_nonneg_right (hw a c).2 (abs_nonneg _)
  have habs {F G : I → ℝ} (hh : ∀ i, |F i| ≤ G i) : |p.expect F| ≤ p.expect G := by
    apply abs_le.mpr
    constructor
    · rw [← expect_neg]
      exact expect_mono _ fun i => (abs_le.mp (hh i)).1
    · exact expect_mono _ fun i => (abs_le.mp (hh i)).2
  rw [infoPairs,empirical_H,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    div_mul_eq_mul_div,← expect_sub,defect,← expect_mul_left]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply habs
  intro i
  rw [← expect_sub,← expect_mul_left]
  exact habs (h i)

end Pin
end Visibility
