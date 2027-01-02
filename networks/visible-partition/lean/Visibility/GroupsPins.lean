module
public import Visibility.GroupsPairs
public import Visibility.GroupsSlots
public import Visibility.GroupsGoals

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! One more noisy class label at a vertex. The displacement of the reference
posterior pays for its covariances. -/

set_option linter.unusedSectionVars false

namespace Split
open SBM MarkFlow Twin
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  (π : Grouping L C) {n : ℕ}

/-- A noisy copy of the class of vertex `j`. -/
def pin (j : Fin n) : Side (Labels n L) C := (Side.classNoise π).atLabel j

theorem pin_weight (j : Fin n) (x : Labels n L) (y : C) :
    ((pin π j).kernel x).weight y = scale C*(1+inClass π j y x) := rfl

theorem weigh {X Y : Type*} [Fintype X] [Fintype Y] (P : FiniteLaw X) (K : X → FiniteLaw Y)
    (y : Y) (f : X → ℝ) : (P.output K).weight y*(P.posterior K y).expect f =
      P.expect fun x => f x*(K x).weight y := by
  rw [expect,Finset.mul_sum,expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,bayes]
  ring

theorem pin_output (P : FiniteLaw (Labels n L)) (j : Fin n) (y : C) :
    (P.output (pin π j).kernel).weight y = scale C*(1+(coarse π P j).val y) := by
  change P.expect (fun x => ((pin π j).kernel x).weight y) = _
  simp only [pin_weight,expect_mul_left,expect_add,expect_const]
  rfl

theorem pin_floor (P : FiniteLaw (Labels n L)) (j : Fin n) (y : C) :
    1+(coarse π P j).val y ∈ Set.Icc (1:ℝ) 2 := by
  have h₁ := (coarse π P j).property.1 y
  have h₂ := Finset.single_le_sum (fun c _ => (coarse π P j).property.1 c) (Finset.mem_univ y)
  rw [(coarse π P j).property.2] at h₂
  exact ⟨by linarith,by linarith⟩

theorem pin_mean (P : FiniteLaw (Labels n L)) (j : Fin n) (y : C) (f : Labels n L → ℝ) :
    (P.posterior (pin π j).kernel y).expect f =
      (P.expect f+P.expect fun x => f x*inClass π j y x)/(1+(coarse π P j).val y) := by
  have h := weigh P (pin π j).kernel y f
  have hp := (pin_floor π P j y).1
  have hs := scale_pos C
  rw [pin_output] at h
  simp only [pin_weight] at h
  have he : P.expect (fun x => f x*(scale C*(1+inClass π j y x))) =
      scale C*(P.expect f+P.expect fun x => f x*inClass π j y x) := by
    rw [← expect_add,← expect_mul_left]
    exact expect_congr _ fun x => by ring
  rw [he,mul_assoc] at h
  rw [eq_div_iff (by linarith),mul_comm]
  exact mul_left_cancel₀ hs.ne' h

/-- The move of a class posterior is a covariance. -/
theorem pin_move (P : FiniteLaw (Labels n L)) (i j : Fin n) (c y : C) :
    (coarse π (P.posterior (pin π j).kernel y) i).val c-(coarse π P i).val c =
      classCov π P i j c y/(1+(coarse π P j).val y) := by
  have hp := (pin_floor π P j y).1
  change (P.posterior (pin π j).kernel y).expect (inClass π i c)-P.expect (inClass π i c) = _
  rw [pin_mean,div_sub' (by linarith),classCov,covariance]
  congr 1
  change _-(1+P.expect (inClass π j y))*_ = _
  ring

theorem cov_row (P : FiniteLaw (Labels n L)) (i j : Fin n) (c : C) :
    ∑ y, classCov π P i j c y = 0 := by
  simp only [classCov,covariance,Finset.sum_sub_distrib,← Finset.mul_sum,← expect_fintype_sum,
    inClass_sum,expect_const,mul_one,sub_self]

/-- The covariances after one more pin at the second vertex. -/
theorem cov_after (P : FiniteLaw (Labels n L)) (i j : Fin n) (c e y : C) :
    classCov π (P.posterior (pin π j).kernel y) i j c e =
      (1+if e = y then 1 else 0)/(1+(coarse π P j).val y)*(classCov π P i j c e-
        classCov π P i j c y*(coarse π P j).val e/(1+(coarse π P j).val y)) := by
  have hp := (pin_floor π P j y).1
  have hz : 1+(coarse π P j).val y ≠ 0 := by linarith
  have h₁ (x : Labels n L) : inClass π j e x*inClass π j y x =
      (if e = y then 1 else 0)*inClass π j e x := by
    unfold inClass
    by_cases h : e = y
    · subst h
      split <;> simp
    · by_cases h' : π.val (x j) = e
      · rw [ite_eq_right (fun h'' => h (h'.symm.trans h''))]
        simp [h]
      · simp [h']
  have a₁ : (P.posterior (pin π j).kernel y).expect
      (fun x => inClass π i c x*inClass π j e x) =
      (1+if e = y then 1 else 0)*P.expect (fun x => inClass π i c x*inClass π j e x)/
        (1+(coarse π P j).val y) := by
    rw [pin_mean]
    congr 1
    rw [add_mul,one_mul,← expect_mul_left]
    congr 1
    exact expect_congr _ fun x => by rw [mul_assoc,h₁]; ring
  have a₂ : (P.posterior (pin π j).kernel y).expect (inClass π j e) =
      (1+if e = y then 1 else 0)*P.expect (inClass π j e)/(1+(coarse π P j).val y) := by
    rw [pin_mean]
    congr 1
    rw [add_mul,one_mul,← expect_mul_left]
    congr 1
    exact expect_congr _ fun x => h₁ x
  have a₃ := pin_move π P i j c y
  rw [classCov,covariance,a₁,a₂]
  change _-(coarse π (P.posterior (pin π j).kernel y) i).val c*_ = _
  rw [← sub_eq_iff_eq_add.mpr (sub_add_cancel _ _).symm] at a₃
  have a₄ : (coarse π (P.posterior (pin π j).kernel y) i).val c =
      (coarse π P i).val c+classCov π P i j c y/(1+(coarse π P j).val y) := by linarith
  rw [a₄]
  change _ = _/_*((P.expect _-(coarse π P i).val c*(coarse π P j).val e)-_)
  change _-_*((1+if e = y then 1 else 0)*(coarse π P j).val e/_) = _
  field_simp
  ring

/-- Total squared distance of the class posteriors from fixed messages. -/
def away (V : Fin n → Msg C) (Q : FiniteLaw (Labels n L)) : ℝ :=
  ∑ i, gapSq (coarse π Q i) (V i)

/-- The covariances with the class of one vertex. -/
def covAt (Q : FiniteLaw (Labels n L)) (j : Fin n) : ℝ :=
  ∑ i, ∑ c, ∑ y, classCov π Q i j c y^2

theorem covAt_nonneg (Q : FiniteLaw (Labels n L)) (j : Fin n) : 0 ≤ covAt π Q j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem away_nonneg (V : Fin n → Msg C) (Q : FiniteLaw (Labels n L)) : 0 ≤ away π V Q :=
  Finset.sum_nonneg fun _ _ => gapSq_nonneg _ _

theorem covAt_sum (Q : FiniteLaw (Labels n L)) :
    1/(n:ℝ)*∑ j, covAt π Q j = classDep π Q := by
  rw [classDep]
  congr 1
  unfold covAt
  rw [Finset.sum_comm]

theorem scale_total : scale C*((Fintype.card C:ℝ)+1) = 1 := by
  unfold scale
  exact inv_mul_cancel₀ (by positivity)

theorem pin_step {a k u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (1+u)*a^2+2*a*k+(k^2/8-8*a^2*(u-v)^2) ≤ (1+u)*(a+k/(1+v))^2 := by
  have hz : 0 < 1+v := by linarith
  obtain ⟨r,hr⟩ : ∃ r, r = k/(1+v) := ⟨_,rfl⟩
  have hk : k = r*(1+v) := by rw [hr]; field_simp
  rw [← hr,hk]
  have h₁ : (r*(1+v))^2 ≤ 4*r^2 := by nlinarith [sq_nonneg r,mul_nonneg hv (sq_nonneg r)]
  nlinarith [sq_nonneg (r+2*a*(u-v)),mul_nonneg hu (sq_nonneg r),sq_nonneg (a*(u-v))]

/-- One more pin moves the reference posterior at least by its covariances, up
to the error of the prediction. -/
theorem pin_gain (V : Fin n → Msg C) (P Q : FiniteLaw (Labels n L)) (j : Fin n) :
    scale C/8*covAt π Q j ≤
      twin (pin π j).kernel (pin π j).kernel (fun _ Q => away π V Q) P Q-away π V Q+
        8*scale C*(away π V Q*gapSq (coarse π P j) (coarse π Q j)) := by
  have hs := scale_pos C
  let u := (coarse π P j).val
  let v := (coarse π Q j).val
  have hsum : ∑ y, (1+u y) = Fintype.card C+1 := by
    rw [Finset.sum_add_distrib,(coarse π P j).property.2]
    simp
  let a := fun i c => (coarse π Q i).val c-(V i).val c
  let K := fun i c y => classCov π Q i j c y
  have ht : twin (pin π j).kernel (pin π j).kernel (fun _ Q => away π V Q) P Q =
      ∑ i, ∑ c, ∑ y, scale C*((1+u y)*(a i c+K i c y/(1+v y))^2) := by
    change ∑ y, (P.output (pin π j).kernel).weight y*away π V (Q.posterior (pin π j).kernel y) = _
    have h (y : C) : (P.output (pin π j).kernel).weight y*
        away π V (Q.posterior (pin π j).kernel y) =
        ∑ i, ∑ c, scale C*((1+u y)*(a i c+K i c y/(1+v y))^2) := by
      rw [pin_output,away,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gapSq,Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hm := pin_move π Q i j c y
      have he : (coarse π (Q.posterior (pin π j).kernel y) i).val c-(V i).val c =
          a i c+K i c y/(1+v y) := by
        simp only [a,K,v]
        linarith
      rw [he,mul_assoc]
    simp only [h]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hcell (i c) : a i c^2+scale C*∑ y, (K i c y^2/8-8*a i c^2*(u y-v y)^2) ≤
      ∑ y, scale C*((1+u y)*(a i c+K i c y/(1+v y))^2) := by
    have h := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      pin_step (a := a i c) (k := K i c y) ((coarse π P j).property.1 y)
        ((coarse π Q j).property.1 y) (by linarith [(pin_floor π Q j y).2])
    have h₁ : ∑ y, ((1+u y)*a i c^2+2*a i c*K i c y+(K i c y^2/8-8*a i c^2*(u y-v y)^2)) =
        (Fintype.card C+1)*a i c^2+∑ y, (K i c y^2/8-8*a i c^2*(u y-v y)^2) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hsum,
        ← Finset.mul_sum,cov_row,mul_zero,add_zero]
    rw [h₁] at h
    rw [← Finset.mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_left h hs.le)
    rw [mul_add,← mul_assoc,scale_total,one_mul]
  have hf := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcell i c
  rw [← ht] at hf
  have he : ∑ i, ∑ c, (a i c^2+scale C*∑ y, (K i c y^2/8-8*a i c^2*(u y-v y)^2)) =
      away π V Q+scale C/8*covAt π Q j-
        8*scale C*(away π V Q*gapSq (coarse π P j) (coarse π Q j)) := by
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_sub,← Finset.mul_sum,
      ← Finset.sum_div]
    have e₁ : ∑ i, ∑ c, a i c^2 = away π V Q := rfl
    have e₂ : ∑ i, ∑ c, ∑ y, K i c y^2 = covAt π Q j := rfl
    have e₃ : ∑ i, ∑ c, 8*a i c^2*∑ y, (u y-v y)^2 =
        8*(away π V Q*gapSq (coarse π P j) (coarse π Q j)) := by
      rw [← e₁,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [gapSq]; ring
    rw [e₁,e₂,e₃]
    ring
  rw [he] at hf
  linarith

/-- The covariances with a vertex that has just been pinned. -/
theorem covAt_after (Q : FiniteLaw (Labels n L)) (j : Fin n) (y : C) :
    covAt π (Q.posterior (pin π j).kernel y) j ≤ 8*(1+Fintype.card C)*covAt π Q j := by
  have hz := pin_floor π Q j y
  have hz' : 0 < 1+(coarse π Q j).val y := by linarith [hz.1]
  unfold covAt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hy : classCov π Q i j c y^2 ≤ ∑ e, classCov π Q i j c e^2 :=
    Finset.single_le_sum (f := fun e => classCov π Q i j c e^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  have h (e : C) : classCov π (Q.posterior (pin π j).kernel y) i j c e^2 ≤
      8*classCov π Q i j c e^2+8*classCov π Q i j c y^2 := by
    rw [cov_after,mul_pow]
    have h₁ : ((1+if e = y then (1:ℝ) else 0)/(1+(coarse π Q j).val y))^2 ≤ 4 := by
      have : (1+if e = y then (1:ℝ) else 0)/(1+(coarse π Q j).val y) ≤ 2 := by
        rw [div_le_iff₀ hz']
        split <;> linarith [hz.1]
      have h₀ : 0 ≤ (1+if e = y then (1:ℝ) else 0)/(1+(coarse π Q j).val y) := by
        apply div_nonneg _ hz'.le
        split <;> norm_num
      nlinarith
    have hr : |(coarse π Q j).val e/(1+(coarse π Q j).val y)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg ((coarse π Q j).property.1 e) hz'.le),div_le_one hz']
      linarith [(pin_floor π Q j e).2,hz.1]
    have h₂ : (classCov π Q i j c e-classCov π Q i j c y*(coarse π Q j).val e/
        (1+(coarse π Q j).val y))^2 ≤ 2*classCov π Q i j c e^2+2*classCov π Q i j c y^2 := by
      have h₃ : (classCov π Q i j c y*(coarse π Q j).val e/(1+(coarse π Q j).val y))^2 ≤
          classCov π Q i j c y^2 := by
        rw [mul_div_assoc,mul_pow]
        have := (sq_le_one_iff_abs_le_one _).mpr hr
        nlinarith [sq_nonneg (classCov π Q i j c y)]
      nlinarith [sq_nonneg (classCov π Q i j c e+classCov π Q i j c y*(coarse π Q j).val e/
        (1+(coarse π Q j).val y))]
    have := mul_le_mul h₁ h₂ (sq_nonneg _) (by norm_num)
    linarith
  apply (Finset.sum_le_sum fun e _ => h e).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hq : (0:ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
  nlinarith

end Split
end Visibility
