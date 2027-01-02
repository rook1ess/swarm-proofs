module
public import Visibility.MarkedProjection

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

variable {s d : ℝ} {u : X → ℝ} {y y' : Y}

theorem output_change (he : ∀ x, (W.kernel x).weight y' = (W.kernel x).weight y*(s*u x)) :
    (P.output W.kernel).weight y' =
      (P.output W.kernel).weight y*(s*(P.posterior W.kernel y).expect u) := by
  change P.expect (fun x => (W.kernel x).weight y') = _
  rw [← expect_mul_left]
  simp only [he,expect,Finset.mul_sum,← mul_assoc,bayes]

theorem response_log (y : Y) (z : Z) :
    response P W V y z =
    log ((P.output (W.append V).kernel).weight (y,z)) -
      log ((P.output W.kernel).weight y) - log (V.base.weight z) := by
  rw [W.split_output,log_mul (W.output_pos _ _).ne' (V.output_pos _ _).ne',
    response,Side.score,log_div (V.output_pos _ _).ne' (V.full _).ne']
  ring

theorem response_change (hs : 0 < s) (hu : ∀ x, 0 < u x)
    (he : ∀ x, (W.kernel x).weight y' = (W.kernel x).weight y*(s*u x)) (z : Z) :
    response P W V y' z - response P W V y z =
      log (((P.posterior W.kernel y).posterior V.kernel z).expect u) -
      log ((P.posterior W.kernel y).expect u) := by
  have hj (x) : ((W.append V).kernel x).weight (y',z) =
      ((W.append V).kernel x).weight (y,z)*(s*u x) := by
    change (W.kernel x).weight y'*(V.kernel x).weight z = (W.kernel x).weight y*(V.kernel x).weight z*(s*u x)
    rw [he];ring
  have hp (Q : FiniteLaw X) := Q.expect_pos hu
  rw [response_log,response_log,output_change P W he,output_change P (W.append V) hj,
    W.split_post,log_mul ((W.append V).output_pos _ _).ne' (mul_pos hs (hp _)).ne',
    log_mul (W.output_pos _ _).ne' (mul_pos hs (hp _)).ne',
    log_mul hs.ne' (hp _).ne',log_mul hs.ne' (hp _).ne']
  ring

theorem log_distance {x y : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |log x-log y| ≤ |x-y|/d := by
  have h {a b : ℝ} (ha : d ≤ a) (hb : d ≤ b) : log a - log b ≤ |a-b|/d := by
    have hp := hd.trans_le hb
    rw [← log_div (hd.trans_le ha).ne' hp.ne']
    apply (log_le_sub_one_of_pos (div_pos (hd.trans_le ha) hp)).trans
    rw [div_sub_one hp.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hp.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hd hb)
  exact abs_sub_le_iff.mpr ⟨h hx hy,by rw [abs_sub_comm];exact h hy hx⟩

theorem score_step (hs : 0 < s) (hd : 0 < d) (hu : ∀ x, d ≤ u x)
    (he : ∀ x, (W.kernel x).weight y' = (W.kernel x).weight y*(s*u x)) (z : Z) :
    (response P W V y' z - response P W V y z)^2 ≤
      (((P.posterior W.kernel y).posterior V.kernel z).expect u -
       (P.posterior W.kernel y).expect u)^2/d^2 := by
  have hh (Q : FiniteLaw X) : d ≤ Q.expect u :=
    (Q.expect_const _).symm.le.trans (Q.expect_mono hu)
  rw [response_change P W V hs (fun x => hd.trans_le (hu x)) he,← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (log_distance hd (hh _) (hh _)) 2).trans_eq
  rw [div_pow,sq_abs]

end MarkFlow
end Visibility
