module
public import Visibility.ColumnSlope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin Real
namespace Side
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : Side X Y) (V : Side X Z) (P : FiniteLaw X)

def score (y : Y) := log ((P.output W.kernel).weight y / W.base.weight y)
def direct (x : X) (y : Y) := log ((W.kernel x).weight y / W.base.weight y)

theorem score_mean : (P.output W.kernel).expect (W.score P) = W.info P := rfl

theorem score_exp (y : Y) : exp (W.score P y) = P.expect (fun x => exp (W.direct x y)) := by
  simp only [score,direct,exp_log (div_pos (W.positive _ _) (W.full _)),
    exp_log (div_pos (W.output_pos P _) (W.full _)),expect_div]
  rfl

theorem score_stable {D : ℝ} {y z : Y} (h : ∀ x, |W.direct x y - W.direct x z| ≤ D) :
    |W.score P y - W.score P z| ≤ D := by
  have he {a b} (hh : ∀ x, W.direct x a - W.direct x b ≤ D) :
      W.score P a - W.score P b ≤ D := by
    rw [sub_le_iff_le_add,← exp_le_exp,exp_add,score_exp,score_exp,← expect_mul_left]
    exact expect_mono _ fun x => by rw [← exp_add,exp_le_exp]; linarith [hh x]
  exact abs_sub_le_iff.mpr ⟨he (fun x => (abs_sub_le_iff.mp (h x)).1),
    he (fun x => (abs_sub_le_iff.mp (h x)).2)⟩

omit [Fintype X] in
theorem direct_append (x : X) (y : Y) (z : Z) :
    (W.append V).direct x (y,z) = W.direct x y + V.direct x z := by
  change log (((W.kernel x).weight y * (V.kernel x).weight z) /
    (W.base.weight y * V.base.weight z)) = _
  rw [mul_div_mul_comm,log_mul (div_pos (W.positive _ _) (W.full _)).ne'
    (div_pos (V.positive _ _) (V.full _)).ne']
  rfl

theorem score_append (y : Y) (z : Z) :
    (W.append V).score P (y,z) = W.score P y + V.score (P.posterior W.kernel y) z := by
  rw [score,W.split_output]
  change log ((_ * _) / (W.base.weight y * V.base.weight z)) = _
  rw [mul_div_mul_comm,log_mul (div_pos (W.output_pos P _) (W.full _)).ne'
    (div_pos (V.output_pos _ _) (V.full _)).ne']
  rfl

theorem direct_bound : ∃ D : ℝ, 0 < D ∧ ∀ x y, |W.direct x y| ≤ D := by
  obtain ⟨C,hC,h⟩ := bounded (fun z : X × Y => W.direct z.1 z.2)
  exact ⟨C,hC,fun x y => h (x,y)⟩

def deviation (c : ℝ) := (P.output W.kernel).expect fun y => |W.score P y - c|

theorem Iso.deviation_eq {W : Side X Y} {V : Side X Z} (h : W.Iso V) (P : FiniteLaw X) (c : ℝ) :
    W.deviation P c = V.deviation P c := by
  apply Fintype.sum_equiv h.e
  intro y
  dsimp only
  rw [score,score,h.output,h.base]

end Side
end Visibility
