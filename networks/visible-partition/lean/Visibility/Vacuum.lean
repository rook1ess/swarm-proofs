module
public import Visibility.AverageForecast

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real Astra.Binary
namespace Star
variable {n k : ℕ} {b t : ℝ}

theorem log_missing {x : ℝ} (hx : x ≤ 1/2) :
    |Real.log (1-x) + x| ≤ 2*x^2 := by
  have h : 0 < 1-x := by linarith
  have h' := Real.one_sub_inv_le_log_of_pos h
  have hb : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos h,sq_nonneg x]⟩

def occupied (z : Fin k → Fin n) := Finset.univ.image z

def vacuum (h : Fin n → ℝ) (z : Fin k → Fin n) :=
  ∏ i, if i ∈ occupied z then 1 else 1-h i

theorem vacuum_pos (h : Fin n → ℝ) (hs : ∀ i, h i ≤ 1/2) (z : Fin k → Fin n) :
    0 < vacuum h z :=
  Finset.prod_pos fun i _ => by split; exact one_pos; linarith [hs i]

theorem vacuum_le (h : Fin n → ℝ) (hp : ∀ i, 0 ≤ h i) (hs : ∀ i, h i ≤ 1/2)
    (z : Fin k → Fin n) : vacuum h z ≤ 1 := by
  apply le_trans _ (Finset.prod_const_one (s := Finset.univ (α := Fin n))).le
  apply Finset.prod_le_prod₀
  · intro i _
    split <;> linarith [hs i]
  · intro i _
    split <;> linarith [hp i]

theorem vacuum_control (h : Fin n → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hp : ∀ i, 0 ≤ h i) (hu : ∀ i, h i ≤ d) (hu' : d ≤ 1/2) (z : Fin k → Fin n) :
    |Real.log (vacuum h z) + ∑ i, h i| ≤ n*(2*d^2)+k*d := by
  let f := fun i => if i ∈ occupied z then (1:ℝ) else 1-h i
  have hs (i) : 0 < f i := by unfold f; split; exact one_pos; linarith [hu i]
  have h₀ (i) : |Real.log (f i) + h i| ≤ 2*d^2 + (if i ∈ occupied z then d else 0) := by
    unfold f
    split
    · rw [Real.log_one,zero_add,abs_of_nonneg (hp i)]
      linarith [hu i,sq_nonneg d]
    · rw [add_zero]
      exact (log_missing ((hu i).trans hu')).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp i) (hu i) _) (by norm_num))
  have hc : (occupied z).card ≤ k := Finset.card_image_le.trans (by simp)
  change |Real.log (∏ i, f i) + ∑ i, h i| ≤ _
  rw [Real.log_prod (fun i _ => (hs i).ne'),← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => h₀ i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hd)

theorem vacuum_error (hn : 0 < (n:ℝ)) (sm : Small (t/n) b)
    (h : Fin n → ℝ) (hp : ∀ i, 0 < h i) (hu : ∀ i, h i ≤ b) (z : Fin k → Fin n) :
    |Real.exp t * vacuum (fun i => t/n*h i) z - Real.exp (t - t/n*∑ i, h i)| ≤
      Real.exp t * ((2*t^2*b^2+k*t*b)/n) := by
  let p := fun i => t/n*h i
  have hl (i) : 0 ≤ p i := (mul_pos sm.pos (hp i)).le
  have hh (i) : p i ≤ t/n*b := mul_le_mul_of_nonneg_left (hu i) sm.pos.le
  have ht : t/n*b ≤ 1/2 := sm.bound le_rfl
  have hv := vacuum_pos p (fun i => (hh i).trans ht) z
  have he := vacuum_control p (mul_pos sm.pos sm.hpos).le hl hh ht z
  have he' : (∑ i, p i) = t/n*∑ i, h i := (Finset.mul_sum _ _ _).symm
  rw [he'] at he
  have hle : Real.log (vacuum p z) ≤ 0 := Real.log_nonpos hv.le
    (vacuum_le p hl (fun i => (hh i).trans ht) z)
  change |Real.exp t * vacuum p z - _| ≤ _
  rw [← Real.exp_log hv,← Real.exp_add]
  apply (exp_lip_below (T := t)
    (add_le_of_nonpos_right hle)
    (sub_le_self _ (he' ▸ Finset.sum_nonneg (s := Finset.univ) (fun i _ => hl i)))).trans
  rw [show t + Real.log (vacuum p z) - (t - t/n*∑ i, h i) =
    Real.log (vacuum p z) + t/n*∑ i, h i by ring]
  exact mul_le_mul_of_nonneg_left (he.trans_eq (by field_simp)) (Real.exp_pos _).le

end Star
end Visibility
