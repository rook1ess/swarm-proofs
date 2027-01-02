module
public import Visibility.PredictionDrift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open Astra.Binary Dissipation
variable [DecidableEq I] (A : Side X (Obs I)) {d b t : ℝ} {f : I → X → ℝ}

theorem coordinate_control (ht : 0 < t) (hd : 0 < d)
    (hf : ∀ i x, f i x ∈ Set.Icc d b) (i : I) (y : Obs I)
    (he : y i = false → ∀ x, (A.kernel x).weight (toggle i y) =
      (A.kernel x).weight y * (t*f i x)) (x : X) (z : Z) :
    (if y i then 0 else (A.kernel x).weight (toggle i y) *
        (response P A V (toggle i y) z-response P A V y z)^2) ≤
      t*b/d^2*((A.kernel x).weight y*movement (P.posterior A.kernel y) V (f i) z) := by
  have hb := hd.trans_le ((hf i x).1.trans (hf i x).2)
  have hw := A.positive x y
  cases hy : y i
  · rw [ite_eq_right (by simp : false ≠ true),he hy]
    have hh := score_step P A V ht hd (fun u => (hf i u).1) (he hy) z
    apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hf i x).2 ht.le) hw.le) hh (sq_nonneg _) (by positivity)).trans_eq
    unfold movement; ring
  · simp only [ite_true,movement];positivity

theorem gradient_control (ht : 0 < t) (hd : 0 < d)
    (hf : ∀ i x, f i x ∈ Set.Icc d b)
    (he : ∀ i y, y i = false → ∀ x, (A.kernel x).weight (toggle i y) =
      (A.kernel x).weight y * (t*f i x))
    (x : X) (z : Z) :
    (A.kernel x).expect (Dissipation.gradient (fun y => response P A V y z)) ≤
      t*b/d^2*(A.kernel x).expect
        (fun y => ∑ i, movement (P.posterior A.kernel y) V (f i) z) := by
  rw [gradient_sum,expect]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ =>
    coordinate_control P V A ht hd hf i y (he i y) x z

theorem binary_control (ht : 0 < t) (hd : 0 < d)
    (hf : ∀ i x, f i x ∈ Set.Icc d b)
    (he : ∀ i y, y i = false → ∀ x, (A.kernel x).weight (toggle i y) =
      (A.kernel x).weight y * (t*f i x))
    (hg : ∀ x, ∃ p : I → FiniteLaw Bool, A.kernel x = pi p) :
    Controls A V (cost f (8*(t*b/d^2))) := by
  apply control_from_energy
  intro Q x z
  have hh := gradient_control Q V A ht hd hf he x z
  obtain ⟨p,hp⟩ := hg x
  rw [hp] at hh ⊢
  rw [mul_assoc]
  exact (product_variance p _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

end MarkFlow
end Visibility
