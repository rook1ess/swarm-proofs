module
public import Visibility.PinControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X I A : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
    (p : FiniteLaw I) (V : I → X → A) (f : A → ℝ) (P : FiniteLaw X)

theorem pins_add (m : ℕ) (F G : Eval X) :
    randomPins p V m (fun Q => F Q + G Q) P =
      randomPins p V m F P + randomPins p V m G P := by
  simp only [randomPins,step_add,Finset.sum_add_distrib,add_div]

theorem pins_tower {m : ℕ} (hm : 0 < m) (g : X → ℝ) :
    randomPins p V m (fun Q => Q.expect g) P = P.expect g := by
  simp only [randomPins,step_tower,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hh := Nat.cast_pos (α := ℝ) |>.mpr hm
  field_simp

def signedScore (w : Weight I) (x : X) := p.expect fun i => (w i).val * f (V i x)

theorem score_second {B : ℝ} (hf : ∀ a, |f a| ≤ B) (w : Weight I) :
    P.expect (fun x => (signedScore p V f w x)^2) ≤
      advantage p V f P + B^2 * defect p V P := by
  let S := signedScore p V f w
  have hw (i : I) : |(w i).val| ≤ 1 := abs_le.mpr (w i).property
  have h₁ : P.covariance S S ≤ B^2 * defect p V P := by
    apply variance_table p V P (fun i a => (w i).val * f a)
    intro i a
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw i)).trans (hf a)
  have h₂ : P.expect S ^ 2 ≤ advantage p V f P := by
    unfold S signedScore
    rw [swap_expect]
    apply (sq_expect_le_expect_sq _ _).trans
    refine expect_mono _ fun i => ?_
    rw [expect_mul_left,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hw i))
  simp only [covariance,← sq] at h₁
  change P.expect (fun x => S x ^ 2) ≤ _
  linarith

theorem reward_pins {B : ℝ} (hf : ∀ a, |f a| ≤ B) {m : ℕ} (hm : 0 < m) (w : Weight I) :
    reward p V f P w ^ 2 ≤ randomPins p V m (advantage p V f) P +
      B^2 * ((Fintype.card A:ℝ)/Real.sqrt m) := by
  apply (P.sq_expect_le_expect_sq (fun x => |signedScore p V f w x|)).trans
  simp only [sq_abs]
  have hu := pins_mono p V P m (show (fun Q => Q.expect (fun x => (signedScore p V f w x)^2))
      ≤ (fun Q => advantage p V f Q + B^2 * defect p V Q) from fun Q => score_second p V f Q hf w)
  rw [pins_tower _ _ _ hm,pins_add,pins_mul] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (defect_small p V P m)
    (sq_nonneg _)))

end Pin

namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) (t : ℝ) (f : L → ℝ)

theorem gain_pinned {B : ℝ} (hf : ∀ a, |f a| ≤ B)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Score n) :
    M.gain t f x ^ 2 ≤ M.pinned t f m n + B^2 * ((Fintype.card L:ℝ)/Real.sqrt m) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [gain,Model.joint,expect_bind,
    ← disintegrate (M.iid n) (M.channel t) (fun y g => correlation f x (y,g)),
    pinned,dite_eq_left hn]
  apply (sq_expect_le_expect_sq _ _).trans
  dsimp only
  conv_rhs => rhs; rw [← (M.law n t).expect_const (B^2 * ((Fintype.card L:ℝ)/Real.sqrt m))]
  rw [← expect_add]
  apply expect_mono
  intro g
  have he := Pin.reward_pins (uniform (Fin n)) (fun i (y : Labels n L) => y i)
    f (M.post t g) hf hm (x g)
  simp only [Pin.reward,expect_uniform,Fintype.card_fin] at he
  exact he

end SBM
end Visibility
