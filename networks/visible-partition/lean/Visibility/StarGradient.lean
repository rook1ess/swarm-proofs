module
public import Visibility.LogAverage
public import Visibility.StarFinner

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
open Real
variable {n : ℕ} (p : Edge n → FiniteLaw Bool) {C : ℝ} {R : Fin n → Graph n → ℝ}

theorem sum_log_cost (A : Graph n → Prop) (ha : 0 < prob (pi p) A)
    {f : Fin n → Graph n → ℝ} (hl : ∀ i, LocalStar i (f i))
    {c : Fin n → ℝ} (hc : ∀ i, (pi p).expect (fun x => exp (f i x)) ≤ exp (c i)) :
    ∑ i, ((eventLaw (pi p) A ha).expect (f i) - c i) ≤ 2*(-log (prob (pi p) A)) := by
  let F := fun i x => exp (f i x / 2)
  have hF (i) : LocalStar i (F i) := by
    intro x e u h₁ h₂
    simp only [F,hl i x e u h₁ h₂]
  have he (i) : (pi p).l2 (F i) ≤ exp (c i / 2) := by
    rw [← sq_le_sq₀ (l2_nonneg _ _) (exp_pos _).le,l2_sq]
    simpa only [F,← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      using hc i
  let Q := eventLaw (pi p) A ha
  let G := fun x => (∑ i, f i x)/2
  have h : exp (log (prob (pi p) A) + Q.expect G) ≤ exp (∑ i, c i / 2) := by
    rw [exp_add,exp_log ha]
    apply (mul_le_mul_of_nonneg_left (mean_exp Q G) ha.le).trans
    apply (event_cost (pi p) A ha _ (fun _ => (exp_pos _).le)).trans
    simp only [G,Finset.sum_div,exp_sum]
    apply (star_product p F (fun _ _ => (exp_pos _).le) hF).trans
    exact Finset.prod_le_prod₀ (fun i _ => l2_nonneg _ _) (fun i _ => he i)
  replace h := exp_le_exp.mp h
  simp only [G,expect_div,expect_fintype_sum,← Finset.sum_div,Q] at h
  rw [Finset.sum_sub_distrib]
  linarith only [h]

structure Stars (R : Fin n → Graph n → ℝ) (C : ℝ) : Prop where
  pos : ∀ i x, 0 < R i x
  mean : ∀ i, (pi p).expect (R i) = 1
  star : ∀ i, LocalStar i (R i)
  second : ∀ i, (pi p).expect (fun x => R i x ^ 2) + (pi p).expect (fun x => 1/R i x) ≤ C

def credit (C w u : ℝ) := -log (blend u w) - C*u^2

theorem stars_control (h : Stars p R C) (A : Graph n → Prop) (ha : 0 < prob (pi p) A)
    {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i, credit C ((eventLaw (pi p) A ha).expect (R i)) (u i) ≤
      2*(-log (prob (pi p) A)) := by
  let f := fun i x => -log (blend (u i) (R i x))
  have hl (i) : LocalStar i (f i) := by
    intro x e b h₁ h₂
    simp only [f,h.star i x e b h₁ h₂]
  have hc (i) : (pi p).expect (fun x => exp (f i x)) ≤ exp (C*u i^2) := by
    simp only [f,exp_neg,exp_log (blend_pos (hu i) (h.pos i _)),← one_div]
    exact inv_blend_mean _ (hu i) (h.pos i) (h.mean i) (h.second i)
  apply le_trans _ (sum_log_cost p A ha hl hc)
  apply Finset.sum_le_sum
  intro i _
  have hh := mean_log (eventLaw (pi p) A ha) (fun x => blend (u i) (R i x))
    (fun x => blend_pos (hu i) (h.pos i x))
  rw [blend_mean] at hh
  unfold f credit
  rw [expect_neg]
  exact sub_le_sub (neg_le_neg hh) le_rfl
end NoiseFloor
end Visibility
