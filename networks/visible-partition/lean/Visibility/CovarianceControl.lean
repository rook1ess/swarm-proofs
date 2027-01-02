module
public import Visibility.GraphCriterion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X I A : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
    (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X)

theorem defect_pos : 0 ≤ defect p V P :=
  expect_nonneg _ fun _ => expect_nonneg _ fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem table_cov {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    {g : I → A → ℝ} (hg : ∀ i a, |g i a| ≤ B) {Z : X → ℝ} (hZ : ∀ x, |Z x| ≤ C) :
    |P.covariance (fun x => p.expect (fun i => g i (V i x))) Z| ≤
    B*C*Real.sqrt (defect p V P) := by
  let S := fun x => p.expect fun i => g i (V i x)
  have he := P.expect_mul_sq_le (fun x => S x - P.expect S) (fun x => Z x - P.expect Z)
  have h₁ : P.expect (fun x => (S x - P.expect S)^2) ≤ B^2 * defect p V P := by
    have h := variance_table p V P g hg
    dsimp only at h
    rw [covariance_centered] at h
    simpa only [sq,S] using h
  have h₂ : P.expect (fun x => (Z x - P.expect Z)^2) ≤ C^2 := by
    rw [show P.expect (fun x => (Z x - P.expect Z)^2) = P.covariance Z Z by
      rw [covariance_centered];simp only [sq]]
    apply (covariance_le P Z 0).trans
    apply le_trans _ (P.expect_const _).le
    exact expect_mono _ fun x => by
      rw [sub_zero,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hZ _) _
  rw [covariance_centered,← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  apply he.trans
  apply (mul_le_mul h₁ h₂ (expect_nonneg _ fun _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (defect_pos p V P))).trans_eq
  rw [mul_pow,mul_pow,Real.sq_sqrt (defect_pos _ _ _)]
  ring

def polarity (a : ℝ) := if 0 ≤ a then (1:ℝ) else -1

theorem mean_cov {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    {g : I → A → ℝ} (hg : ∀ i a, |g i a| ≤ B) {Z : X → ℝ} (hZ : ∀ x, |Z x| ≤ C) :
    p.expect (fun i => |P.covariance (fun x => g i (V i x)) Z|) ≤
    B*C*Real.sqrt (defect p V P) := by
  let c := fun i => P.covariance (fun x => g i (V i x)) Z
  let W := fun i a => polarity (c i) * g i a
  have hw (i a) : |W i a| ≤ B := by
    unfold W polarity
    split <;> simpa using hg i a
  apply le_trans _ ((le_abs_self _).trans (table_cov p V P hB hC hw hZ))
  have hh (i) : |c i| = P.covariance (fun x => W i (V i x)) Z := by
    have ht : |c i| = polarity (c i) * c i := by
      unfold polarity
      split
      · rename_i h
        rw [abs_of_nonneg h,one_mul]
      · rename_i h
        rw [abs_of_neg (not_le.mp h),neg_one_mul]
    rw [ht]
    simp only [W,c,covariance,mul_assoc,expect_mul_left,mul_sub]
  have he : p.expect (fun i => |c i|) = P.covariance (fun x => p.expect (fun i => W i (V i x))) Z := by
    simp only [hh,covariance,← expect_mul_right,expect_sub]
    rw [swap_expect,swap_expect p P]
  exact he.le

theorem pinned_defect (m : ℕ) :
    randomPins p V m (fun Q => Real.sqrt (defect p V Q)) P ≤
      Real.sqrt ((Fintype.card A:ℝ)/Real.sqrt m) := by
  apply (Real.le_sqrt (by
    have h := pins_mono p V P m (F := fun _ => 0) (G := fun Q => Real.sqrt (defect p V Q))
      (fun _ => Real.sqrt_nonneg _)
    have hz : randomPins p V m (fun _ => 0) P = 0 := by simp [randomPins,step_const]
    exact hz.symm.le.trans h) (by positivity)).mpr
  have he := pins_jensen p V P m (fun Q => Real.sqrt (defect p V Q))
  simp only [Real.sq_sqrt (defect_pos p V _)] at he
  exact he.trans (defect_small p V P m)

end Pin
end Visibility
