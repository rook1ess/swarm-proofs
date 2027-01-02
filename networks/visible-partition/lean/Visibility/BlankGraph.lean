module
public import Visibility.SelectedFit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real
namespace Net
variable {n : ℕ}

def blank (n : ℕ) : Graph n := fun _ => false

def zeroEstimate : Estimate := ⟨1,fun _ => 1,fun _ _ => 0⟩

def estimateGraph : Procedure := fun n g => if g = blank n then zeroEstimate else rawEstimate n g

theorem estimate_blank (n : ℕ) : estimateGraph n (blank n) = zeroEstimate := ite_eq_left rfl

theorem point_prob {X : Type*} [Fintype X] (P : FiniteLaw X) (y : X) :
    prob P (fun x => x = y) = P.weight y := by
  classical
  unfold prob expect hit
  simp [mul_ite]

theorem edge_twice (n : ℕ) :
    2 * (Fintype.card (Edge n):ℝ) = (n:ℝ)^2 - n := by
  have h := edge_sum (n := n) (fun _ _ => (1:ℝ)) (fun _ _ => rfl)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  linarith

end Net
namespace SBM
open Net
variable {L : Type*} [Fintype L] (M : SBM L) {n : ℕ} {t d : ℝ}

theorem zero_blank (n : ℕ) : prob (M.law n 0) (fun g => g = blank n) = 1 := by
  rw [point_prob]
  change (M.iid n).expect (fun x => (M.channel 0 x).weight (blank n)) = _
  simp [Model.channel,FiniteLaw.pi,blank,coin,Model.rate,clip]

theorem blank_bound (ht : 0 < t) (hd : 0 < d) (hl : ∀ a i, d ≤ M.kernel a i)
    (hn : 0 < n) :
    prob (M.law n t) (fun g => g = blank n) ≤ exp (-(t*d*((n:ℝ)-1)/2)) := by
  rw [point_prob]
  change (M.iid n).expect (fun x => (M.channel t x).weight (blank n)) ≤ _
  apply le_trans _ ((M.iid n).expect_const _).le
  apply expect_mono
  intro x
  have hm := Nat.cast_pos (α := ℝ) |>.mpr hn
  have he (e : Edge n) :
      (coin (M.rate t x e)).weight false ≤ exp (-(t*d/n)) := by
    change 1 - clip (M.rate t x e) ≤ _
    have h : t*d/n ≤ M.rate t x e :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hl _ _) ht.le) hm.le
    by_cases hu : M.rate t x e ≤ 1
    · rw [clip_eq ((by positivity : 0 ≤ t*d/n).trans h) hu]
      linarith [add_one_le_exp (-(t*d/n))]
    · rw [clip,min_eq_right (le_of_not_ge hu),max_eq_right zero_le_one,sub_self]
      exact (exp_pos _).le
  change (∏ e, (coin (M.rate t x e)).weight false) ≤ _
  apply (Finset.prod_le_prod₀ (fun e _ => (coin _).nonneg _) (fun e _ => he e)).trans_eq
  rw [← Real.exp_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  congr 1
  field_simp
  linarith [edge_twice n]

theorem blank_rare (ht : 0 < t) :
    Vanishes (fun n => M.law n t) (fun n g => g = blank n) := by
  obtain ⟨d,_,hd,_,hu⟩ := M.two_sided_bound
  have he : Tendsto (fun n : ℕ => t*d*((n:ℝ)-1)/2) atTop atTop := by
    refine tendsto_atTop.mpr fun A => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (2*A/(t*d)+1))] with n hn
    have h := (div_le_iff₀ (mul_pos ht hd)).mp (show 2*A/(t*d) ≤ (n:ℝ)-1 by linarith)
    linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he))
    (Eventually.of_forall fun _ => prob_nonneg _ _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact M.blank_bound ht hd (fun a i => (hu a i).1) hn

end SBM
end Visibility
