module
public import Visibility.FiniteFieldEstimate
public import Visibility.TransferKL
public import Visibility.LogPrice

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

def copies (k : ℕ) := Side.tensor (fun _ : Fin k => W)

def split_copies (k : ℕ) : (W.append (copies W k)).Iso (copies W (k+1)) :=
  Side.split_tensor (fun _ : Fin (k+1) => W)

theorem copies_post (y : Y) (z : Fin k → Y) :
    P.posterior (copies W (k+1)).kernel (Fin.cons (α := fun _ => Y) y z) =
    (P.posterior W.kernel y).posterior (copies W k).kernel z :=
  ((split_copies W k).post P (y,z)).symm.trans (W.split_post _ P (y,z))

theorem copies_score (y : Y) (z : Fin k → Y) :
    (copies W (k+1)).score P (Fin.cons (α := fun _ => Y) y z) =
    W.score P y + (copies W k).score (P.posterior W.kernel y) z := by
  rw [← W.score_append (copies W k) P y z,Side.score,Side.score,
    (split_copies W k).output P (y,z),(split_copies W k).base (y,z)]
  rfl

theorem empty_score (z : Fin 0 → Y) : (copies W 0).score P z = 0 := by
  have h : (P.output (copies W 0).kernel).weight z = 1 := by
    change P.expect (fun x => ∏ i : Fin 0, (W.kernel x).weight (z i)) = _
    simp
  have e : (copies W 0).base.weight z = 1 := by
    change ∏ i : Fin 0, W.base.weight (z i) = (1:ℝ)
    simp
  rw [Side.score,h,e,div_one,log_one]

theorem score_bounded (h : ∀ x y, |W.direct x y| ≤ B) (y : Y) :
    |W.score P y| ≤ B := by
  rw [abs_le,← exp_le_exp,← exp_le_exp (x := W.score P y),W.score_exp]
  exact ⟨(P.expect_const _).symm.le.trans
      (expect_mono P fun x => exp_le_exp.mpr (abs_le.mp (h x y)).1),
    (expect_mono P fun x => exp_le_exp.mpr (abs_le.mp (h x y)).2).trans_eq (P.expect_const _)⟩

def forecast (x : X) := (W.kernel x).expect (W.score P)

theorem forecast_bound (Q : FiniteLaw X) : Q.expect (forecast P W) ≤ W.info Q := by
  have hc : W.base.expect (fun y => exp (W.score P y)) = 1 := by
    simp only [expect,Side.score,exp_log (div_pos (W.output_pos _ _) (W.full _)),
      mul_div_cancel₀ _ (W.full _).ne']
    exact (P.output W.kernel).total
  have he := variational_kl (W.output_pos Q) W.full (W.score P)
  rw [output_expect,hc,add_sub_cancel_right] at he
  exact he

end MarkFlow
end Visibility
