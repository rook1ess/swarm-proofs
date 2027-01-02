module

public import Astra.AllSlots

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Binary

variable {L Y : Type} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype Y] (S : Sym L)
    {n : ℕ} [NeZero n] (K : Labels n L → FiniteLaw Y) (t : ℝ)

def hitDrift (t : ℝ) (b : L) (p : FiniteLaw (Labels n L)) :=
  ∑ i, t/n*(S.row b (siteBelief p i)-1)

theorem hitDrift_eq (b : L) (p : FiniteLaw (Labels n L)) :
    S.hitDrift t b p = (t*S.r*qreal L)*
      (evalLaw (empirical p) (fun u => u.val b)-(qreal L)⁻¹) := by
  simp only [hitDrift,row,add_sub_cancel_left,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,evalLaw,
    empirical_int,expect_uniform]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hq := qpos L
  field_simp

theorem drift_second (b : L) : (S.model.iid n).after K (fun p => S.hitDrift t b p^2) ≤
    (t*S.r*qreal L)^2 * (1/n) := by
  have h := S.model.first_variance K b
  have hv := S.avg_centered K b
  rw [avgBelief_int] at hv
  rw [fluctuation,covariance_centered] at h
  simp only [hitDrift_eq,mul_pow,after,expect_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold after at hv
  simp only [evalLaw,hv,← sq] at h
  exact h

def hitCost (t : ℝ) := Real.exp (2*t*S.upper)^2*
    (2*(t*S.r*qreal L)^2+2*(4*(t*S.upper)^2)^2)

theorem hit_second :
    (S.model.iid n).after K (fun p => S.hitFee t p^2) ≤ S.hitCost t / n := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < (n:ℝ) := by linarith
  have he : (n:ℝ)*(2*(t/n*S.upper)) = 2*t*S.upper := by field_simp
  let w := 4*(t*S.upper)^2
  have hu : (n:ℝ)*(4*(t/n*S.upper)^2) = w/n := by unfold w; field_simp
  have hz : (w/n)^2 ≤ w^2/n := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hp (by nlinarith)
  let G := Real.exp (2*t*S.upper)
  have hh p : S.hitFee t p^2 ≤ (uniform L).expect (fun b =>
      G^2 * (2*S.hitDrift (n := n) t b p^2 + 2*(w^2/n))) := by
    simp only [hitFee,he,hu]
    apply ((uniform L).sq_expect_le_expect_sq _).trans
    apply expect_mono
    intro b
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg G)
    change (|S.hitDrift t b p| + w/n)^2 ≤ _
    nlinarith only [hz,sq_abs (S.hitDrift t b p),sq_nonneg (|S.hitDrift t b p|-w/n)]
  apply ((S.model.iid n).after_mono K hh).trans
  unfold after
  rw [swap_expect]
  apply le_trans _ ((uniform L).expect_const _).le
  apply expect_mono
  intro b
  simp only [expect_mul_left,expect_add,expect_const]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (S.drift_second K t b) (show (0:ℝ) ≤ 2 by norm_num)) le_rfl)
    (sq_nonneg G)).trans_eq
  unfold hitCost G w
  ring

end Astra.Sym
