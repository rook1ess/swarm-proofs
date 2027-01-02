module

public import Astra.IdleLog

@[expose] public section
noncomputable section
namespace Astra.Binary
open Real FiniteLaw
variable {n : ℕ} {t h : ℝ} {w : Fin n → ℝ}
    (s : Small t h) (hw : ∀ i, w i ∈ Set.Ioc 0 h)

def noEdges (t : ℝ) (w : Fin n → ℝ) (g : Obs (Fin n)) :=
  ∑ i, if g i then 0 else idleDiff t (w i)

def hits (w : Fin n → ℝ) (g : Obs (Fin n)) := ∏ i, if g i then w i else 1

include s hw

theorem drop_idle (g : Obs (Fin n)) :
    (trial (fun _ => 1) t).weight g * hits w g =
    (trial w t).weight g * exp (noEdges t w g) := by
  unfold hits trial noEdges
  rw [Real.exp_sum]
  simp only [pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hh : 0 < 1-t*w i := by linarith [s.bound (hw i).2]
  have hf : 0 < 1-t := by linarith [s.half]
  have hu := mul_pos s.pos (hw i).1
  rw [mul_one]
  cases g i <;> simp only [coin,clip_eq s.pos.le s.domain.2.le,
    clip_eq hu.le (by linarith : t*w i ≤ 1),Bool.false_eq_true,↓reduceIte,exp_zero,mul_one]
  rw [idleDiff,exp_sub,exp_log hf,exp_log hh]
  field_simp

theorem noEdges_abs (g : Obs (Fin n)) : |noEdges t w g| ≤ n*(2*(t*h)) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ : Fin n, 2*(t*h))
  · apply Finset.sum_le_sum
    intro i _
    split
    · simpa using (abs_nonneg _).trans (idle_linear s (hw i)).2
    · exact (idle_linear s (hw i)).2
  · simp

theorem noEdges_mean :
    (trial w t).expect (fun g => |noEdges t w g|) ≤
      |∑ i, t*(w i-1)| + n*(4*(t*h)^2) := by
  let f (_i : Fin n) (b : Bool) := if b then 2*(t*h)^2+2*(t*h) else 2*(t*h)^2
  have hp i (g : Bool) : |(if g then 0 else idleDiff t (w i))-t*(w i-1)| ≤ f i g := by
    have hc := idle_linear s (hw i)
    cases g
    · exact hc.1
    · exact (abs_sub_le _ (idleDiff t (w i)) _).trans (by
        simpa [f,add_comm] using add_le_add hc.2 hc.1)
  have hq g : |noEdges t w g| ≤ |∑ i, t*(w i-1)| + ∑ i, f i (g i) := by
    have h := abs_add_le (∑ i, t*(w i-1)) (noEdges t w g-∑ i, t*(w i-1))
    rw [add_comm _ (_ - _),sub_add_cancel] at h
    apply h.trans
    rw [noEdges,← Finset.sum_sub_distrib]
    exact add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hp i (g i)))
  apply ((trial w t).expect_mono hq).trans
  rw [expect_add,expect_const,expect_sum]
  apply add_le_add le_rfl
  apply le_trans (b := ∑ _ : Fin n, 4*(t*h)^2)
  · apply Finset.sum_le_sum
    intro i _
    have hu : t*w i ∈ Set.Icc (0:ℝ) 1 :=
      ⟨(mul_pos s.pos (hw i).1).le,by linarith [s.bound (hw i).2]⟩
    rw [trial,pi_eval _ i (f i),coin_mean hu]
    simp only [f,↓reduceIte,Bool.false_eq_true]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw i).2 s.pos.le)
      (mul_pos s.pos s.hpos).le]
  · simp

theorem hits_variation :
    ∑ g, |(trial w t).weight g-(trial (fun _ => 1) t).weight g * hits w g| ≤
      exp (n*(2*(t*h))) * (|∑ i, t*(w i-1)| + n*(4*(t*h)^2)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (noEdges_mean s hw) (exp_pos _).le)
  rw [← expect_mul_left,expect]
  apply Finset.sum_le_sum
  intro g _
  rw [drop_idle s hw,abs_sub_comm,← mul_sub_one,abs_mul,abs_of_nonneg ((trial w t).nonneg g)]
  exact mul_le_mul_of_nonneg_left (exp_difference (noEdges_abs s hw g)) ((trial w t).nonneg g)

end Astra.Binary
