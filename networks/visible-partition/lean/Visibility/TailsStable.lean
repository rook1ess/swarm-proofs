module
public import Visibility.TailsData
public import Visibility.GroupsGoals

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Under a weight of the data the posteriors after a layer of marks are close to
the predictions made while the layer is revealed, if the information per mark is
almost the same in the layer and in one more layer. -/

set_option linter.unusedSectionVars false

namespace Tails
open Pin Real Side MarkFlow

section entropy
variable {Y : Type*} [Fintype Y]

theorem kl_square {q r : FiniteLaw Y} (hq : ∀ y, 0 < q.weight y) (hr : ∀ y, 0 < r.weight y) :
    ∑ y, (q.weight y-r.weight y)^2 ≤ 4*Pin.KL q r := by
  have hle (p : FiniteLaw Y) (y : Y) : p.weight y ≤ 1 :=
    (Finset.single_le_sum (fun z _ => p.nonneg z) (Finset.mem_univ y)).trans_eq p.total
  have h (y : Y) : (q.weight y-r.weight y)^2+4*q.weight y-4*r.weight y ≤
      4*(q.weight y*log (q.weight y/r.weight y)) := by
    let a := √(q.weight y)
    let c := √(r.weight y)
    have ha : 0 < a := sqrt_pos.mpr (hq y)
    have hc : 0 < c := sqrt_pos.mpr (hr y)
    have ha₂ : a^2 = q.weight y := sq_sqrt (hq y).le
    have hc₂ : c^2 = r.weight y := sq_sqrt (hr y).le
    have ha₁ : a ≤ 1 := by
      rw [show (1:ℝ) = √1 by simp]
      exact sqrt_le_sqrt (hle q y)
    have hc₁ : c ≤ 1 := by
      rw [show (1:ℝ) = √1 by simp]
      exact sqrt_le_sqrt (hle r y)
    rw [← ha₂,← hc₂]
    have hl : log (a^2/c^2) = -(2*log (c/a)) := by
      rw [← div_pow,log_pow,← inv_div c a,log_inv]
      push_cast
      ring
    have h₁ := log_le_sub_one_of_pos (div_pos hc ha)
    have h₂ : a^2*(c/a) = a*c := by field_simp
    have h₃ : 2*(a^2-a*c) ≤ a^2*log (a^2/c^2) := by
      rw [hl]
      nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)]
    have h₄ : (a^2-c^2)^2 ≤ 4*(a-c)^2 := by
      have h₅ : (a+c)^2 ≤ 4 := by nlinarith
      have h₆ : (a^2-c^2)^2 = (a-c)^2*(a+c)^2 := by ring
      rw [h₆]
      nlinarith [mul_le_mul_of_nonneg_left h₅ (sq_nonneg (a-c))]
    nlinarith
  have hs := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,q.total,r.total] at hs
  change _ ≤ 4*∑ y, q.weight y*log (q.weight y/r.weight y)
  linarith

theorem gated_kl {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (q r : FiniteLaw Y) :
    Pin.KL (gatedLaw hp q) (gatedLaw hp r) = p*Pin.KL q r := by
  rw [Pin.KL,gate_expect]
  have h₁ (y : Y) : log ((gatedLaw hp q).weight (.inl y)/(gatedLaw hp r).weight (.inl y)) =
      log (q.weight y/r.weight y) := congrArg log (mul_div_mul_left _ _ hp.1.ne')
  have h₂ : log ((gatedLaw hp q).weight (.inr ())/(gatedLaw hp r).weight (.inr ())) = 0 :=
    (congrArg log (div_self (sub_pos.mpr hp.2).ne')).trans log_one
  simp only [h₁,h₂,mul_zero,add_zero]
  rfl

end entropy

section labels
variable {L C : Type*} [Fintype L] [Fintype C] [Nonempty C] [DecidableEq C] {n : ℕ} (φ : L → C)

/-- The indicator of the image of the label of a vertex. -/
def mark (i : Fin n) (c : C) (x : Labels n L) : ℝ := if φ (x i) = c then 1 else 0

/-- Squared distance of the one point posteriors from a list of predictions. -/
def far (Q : FiniteLaw (Labels n L)) (R : Fin n → FiniteLaw (Labels n L)) : ℝ :=
  ∑ i, ∑ c, (Q.expect (mark φ i c)-(R i).expect (mark φ i c))^2

theorem far_nonneg (Q : FiniteLaw (Labels n L)) (R : Fin n → FiniteLaw (Labels n L)) :
    0 ≤ far φ Q R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem far_triangle (Q Q' : FiniteLaw (Labels n L)) (R : Fin n → FiniteLaw (Labels n L)) :
    far φ Q (fun _ => Q') ≤ 2*far φ Q R+2*far φ Q' R := by
  unfold far
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => ?_
  nlinarith [sq_nonneg (Q.expect (mark φ i c)+Q'.expect (mark φ i c)-2*(R i).expect (mark φ i c))]

/-- A noisy copy of the image of the label. -/
abbrev hint : Side L C := along (noisy : Side C C) φ

/-- A layer that shows a noisy copy with probability `z`. -/
abbrev thin {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) : Side L (C ⊕ Unit) := gate (hint φ) hz

theorem hint_direct (a : L) (c : C) : |(hint φ).direct a c| ≤ 1 := noisy_direct (φ a) c

theorem thin_direct {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (a : L) (y : C ⊕ Unit) :
    |(thin φ hz).direct a y| ≤ 1 := gate_direct (hint φ) hz zero_le_one (hint_direct φ) a y

theorem hint_output (Q : FiniteLaw (Labels n L)) (i : Fin n) (c : C) :
    (Q.output ((hint φ).atLabel i).kernel).weight c =
      MarkFlow.scale C*(1+Q.expect (mark φ i c)) := by
  change Q.expect (fun x => MarkFlow.scale C*(1+if φ (x i) = c then 1 else 0)) = _
  rw [expect_mul_left,expect_add,expect_const]
  rfl

theorem prediction_gap {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (Q R : FiniteLaw (Labels n L))
    (i : Fin n) : z*(MarkFlow.scale C^2/4)*∑ c, (Q.expect (mark φ i c)-R.expect (mark φ i c))^2 ≤
      Pin.KL (Q.output ((thin φ hz).atLabel i).kernel)
        (R.output ((thin φ hz).atLabel i).kernel) := by
  have h₁ : Pin.KL (Q.output ((thin φ hz).atLabel i).kernel)
      (R.output ((thin φ hz).atLabel i).kernel) =
      z*Pin.KL (Q.output ((hint φ).atLabel i).kernel)
        (R.output ((hint φ).atLabel i).kernel) := by
    change Pin.KL (Q.output (gate ((hint φ).atLabel i) hz).kernel)
      (R.output (gate ((hint φ).atLabel i) hz).kernel) = _
    rw [gate_output,gate_output,gated_kl]
  have h₂ := kl_square (((hint φ).atLabel i).output_pos Q) (((hint φ).atLabel i).output_pos R)
  have h₃ (c : C) : ((Q.output ((hint φ).atLabel i).kernel).weight c-
      (R.output ((hint φ).atLabel i).kernel).weight c)^2 =
      MarkFlow.scale C^2*(Q.expect (mark φ i c)-R.expect (mark φ i c))^2 := by
    rw [hint_output,hint_output]
    ring
  simp only [h₃,← Finset.mul_sum] at h₂
  rw [h₁,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hz.1.le
  linarith

/-- The information of one noisy copy at every vertex. -/
def supply (Q : FiniteLaw (Labels n L)) : ℝ := ∑ i, ((hint φ).atLabel i).info Q

theorem thin_sum {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (Q : FiniteLaw (Labels n L)) :
    ∑ i, ((thin φ hz).atLabel i).info Q = z*supply φ Q := by
  rw [supply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => gate_info Q ((hint φ).atLabel i) hz

theorem thin_lower {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (Q : FiniteLaw (Labels n L)) :
    z*supply φ Q ≤ ((thin φ hz).column n).info Q := by
  rw [← thin_sum φ hz]
  exact tensor_lower Q _

theorem supply_le (Q : FiniteLaw (Labels n L)) : supply φ Q ≤ n := by
  have h (i : Fin n) : ((hint φ).atLabel i).info Q ≤ 1 :=
    info_le ((hint φ).atLabel i) Q fun x y => hint_direct φ (x i) y
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

theorem thin_upper {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (Q : FiniteLaw (Labels n L)) :
    ((thin φ hz).column n).info Q ≤ z*n := by
  refine (tensor_upper (fun i : Fin n => (thin φ hz).atLabel i) Q).trans ?_
  refine le_trans (expect_mono _ fun y => ?_)
    ((Q.output ((thin φ hz).column n).kernel).expect_const (z*n)).le
  exact (thin_sum φ hz _).trans_le (mul_le_mul_of_nonneg_left (supply_le φ _) hz.1.le)

end labels

section late
variable {X Y Z Ω : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Ω]

/-- An earlier observation does not raise the information of a later one by more
than it carries itself. -/
theorem late_info (A : Side X Ω) (F : Side X Y) (V : Side X Z) (P : FiniteLaw X) {c : ℝ}
    (h : ∀ Q, F.info Q ≤ c) : condition (A.append F).kernel V.info P ≤
      condition A.kernel V.info P+c := by
  have h₁ := (A.append F).append_info V P
  have h₂ := (A.append V).append_info F P
  have h₃ := A.append_info F P
  have h₄ := A.append_info V P
  have h₅ := (Iso.rotate A F V).info_eq P
  have h₆ : 0 ≤ condition A.kernel F.info P := expect_nonneg _ fun _ => F.info_pos _
  have h₇ : condition (A.append V).kernel F.info P ≤ c :=
    (expect_mono _ fun _ => h _).trans_eq (expect_const _ _)
  linarith

end late

end Tails
end Visibility
