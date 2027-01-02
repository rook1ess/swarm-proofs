module
public import Visibility.EdgeMoment

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

open Real

theorem prod_abs {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

theorem signed_abs {x : ℝ} (hx : |x| ≤ 1) (a : Bool) : |x * sign a| ≤ 1 := by
  simpa [abs_mul]

theorem kernel_range {u d x : ℝ} (hu : 0 < u) (hd : 0 < d) (h : d < √u) (hx : |x| ≤ 1) :
    0 < u + d * √u * x ∧ u + d * √u * x ≤ 2*u := by
  have hs : d * √u < u := (mul_lt_mul_of_pos_right h (sqrt_pos.mpr hu)).trans_eq
    (mul_self_sqrt hu.le)
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (show 0 ≤ d * √u by positivity)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (show 0 ≤ d * √u by positivity)
  constructor <;> linarith

def cost (b : ℝ) := exp (2*b) * exp (1/2)

theorem cost_pos (b : ℝ) : 0 < cost b := by unfold cost; positivity

variable {n : ℕ} {u : Edge n → ℝ} {w : Fin n → ℝ} {b d : ℝ}

theorem perturb_second (hn : 1 ≤ (n : ℝ)) (hu : ∀ e, 0 < u e)
    (hb : ∀ e, u e ≤ b) (h : 2*b ≤ n) (hb0 : 0 < b)
    (hd : d^2 ≤ 1/2) (hw : ∀ i, |w i| ≤ 1) :
    (toss (refProb u)).expect (fun g =>
      density (signs (Fin n)) (refProb u) (perturbed u w d) g ^ 2) ≤ cost b := by
  have hn' : (0 : ℝ) < n := by linarith
  have h' (e) : u e < (n : ℝ) := by linarith [hb e]
  have hp (e) : refProb u e ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (hu e) hn', (div_lt_one hn').mpr (h' e)⟩
  rw [mix_second _ hp]
  apply le_trans _ ((signs (Fin n)).expect_const (cost b)).le
  apply expect_mono
  intro x
  have hxy (y : Bits n) := cross_bound hn hu hb h hb0 hd
    (fun i => coeffs w x i * sign (y i)) (fun i => signed_abs (coeffs_bound hw x i) (y i))
  simp only [factor_identity hn' hu h']
  apply (expect_mono _ hxy).trans
  rw [expect_mul_left]
  exact mul_le_mul_of_nonneg_left (signs_bound hn' _ (coeffs_bound hw x) hd) (exp_pos _).le

/-- Conditional comparison, uniform in all publicly revealed parent labels. -/
theorem perturb_compare (hn : 1 ≤ (n : ℝ)) (hu : ∀ e, 0 < u e)
    (hb : ∀ e, u e ≤ b) (h : 2*b ≤ n) (hb0 : 0 < b)
    (hd : d^2 ≤ 1/2) (hw : ∀ i, |w i| ≤ 1) (hd0 : 0 < d) (hd' : ∀ e, d < √(u e)) :
    let P := toss (refProb u)
    let Q := mix (signs (Fin n)) (perturbed u w (d/2))
    Controls P Q (cost b) ∧ Controls Q P (cost b) := by
  have hn' : (0 : ℝ) < n := by linarith
  have hp (e) : refProb u e ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (hu e) hn', (div_lt_one hn').mpr (by linarith [hb e])⟩
  have hq (x : Bits n) (e) : perturbed u w d x e ∈ Set.Icc (0 : ℝ) 1 := by
    have hg := kernel_range (hu e) hd0 (hd' e) (prod_abs
      (signed_abs (hw e.val.1) (x e.val.1)) (signed_abs (hw e.val.2) (x e.val.2)))
    exact ⟨div_nonneg hg.1.le hn'.le, (div_le_one hn').mpr (hg.2.trans (by linarith [hb e]))⟩
  have he : (fun x e => (refProb u e + perturbed u w d x e)/2) = perturbed u w (d/2) := by
    funext x e
    unfold refProb perturbed
    ring
  have hc := mix_compare (signs (Fin n)) hp hq (cost_pos b)
    (perturb_second hn hu hb h hb0 hd hw)
  dsimp only at hc
  rw [he] at hc
  exact hc

end Visibility
