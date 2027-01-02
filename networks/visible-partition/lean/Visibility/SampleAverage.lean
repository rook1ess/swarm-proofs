module
public import Visibility.StarProduct

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Function
variable {L Y : Type*} [Fintype L] [Fintype Y] {n : ℕ} [NeZero n]

def empiricalMean (f : L → ℝ) (x : Labels n L) := (uniform (Fin n)).expect fun i => f (x i)

theorem abs_expect_sum {X : Type*} [Fintype X] (P : FiniteLaw X) (f : X → ℝ) :
    |P.expect f| ≤ P.expect fun x => |f x| := by
  rw [expect,expect]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (P.nonneg _)]).le

omit [NeZero n] in
theorem iid_mean (p : FiniteLaw L) (f : L → ℝ) (i : Fin n) :
    (FiniteLaw.pi (fun _ : Fin n => p)).expect (fun x => f (x i)) = p.expect f := by
  rw [← average_invariant (fun _ : Fin n => p) i]
  unfold average
  simp [expect_const]

theorem iid_fluctuation (p : FiniteLaw L) (f : L → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ a, |f a| ≤ B) :
    (FiniteLaw.pi (fun _ : Fin n => p)).expect
      (fun x => |empiricalMean f x - p.expect f|) ≤ 2*B/Real.sqrt n := by
  classical
  have : Nonempty L := by
    by_contra! h
    have he := p.total
    simp at he
  let P := FiniteLaw.pi fun _ : Fin n => p
  let S := fun x : Labels n L => ∑ i, f (x i)
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm : P.expect S = n * p.expect f := by
    unfold S P
    simp only [expect_fintype_sum,iid_mean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
  have ho : Osc S (fun _ => 2*B) := by
    intro x i a b
    unfold S
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · rw [update_self,update_self]
      exact (abs_sub _ _).trans (by linarith [hf a,hf b])
    · intro j _ hj
      simp [update_of_ne hj]
    · simp
  have hv := variance_coarse (fun _ => p) ho
  rw [covariance_centered] at hv
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← sq] at hv
  have h (x : Labels n L) : empiricalMean f x - p.expect f = (S x - P.expect S) / n := by
    rw [empiricalMean,expect_uniform,Fintype.card_fin,hm,sub_div,mul_div_cancel_left₀ _ hn.ne']
  rw [← sq_le_sq₀ (expect_nonneg _ (fun _ => abs_nonneg _)) (by positivity)]
  apply (P.sq_expect_le_expect_sq _).trans
  simp only [h,sq_abs,div_pow,expect_div,Real.sq_sqrt hn.le]
  apply (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq
  field_simp

namespace Pin
variable {X I A : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
    (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X) (K : X → FiniteLaw Y)

def sample (m : ℕ) (F : Eval X) := condition K (randomPins p V m F) P

theorem sample_mono (m : ℕ) {F G : Eval X} (h : F ≤ G) :
    sample p V P K m F ≤ sample p V P K m G :=
  expect_mono _ fun _ => pins_mono _ _ _ _ h

theorem sample_const {m : ℕ} (hm : 0 < m) (a : ℝ) :
    sample p V P K m (fun _ => a) = a := by simp only [sample,condition,pins_const _ _ _ _ hm,expect_const]

theorem sample_mul (m : ℕ) (a : ℝ) (F : Eval X) :
    sample p V P K m (fun Q => a * F Q) = a * sample p V P K m F := by
  simp only [sample,condition,pins_mul,expect_mul_left]

theorem sample_add (m : ℕ) (F G : Eval X) :
    sample p V P K m (fun Q => F Q + G Q) = sample p V P K m F + sample p V P K m G := by
  simp only [sample,condition,pins_add,expect_add]

theorem sample_tower {m : ℕ} (hm : 0 < m) (g : X → ℝ) :
    sample p V P K m (fun Q => Q.expect g) = P.expect g := by
  simp only [sample,condition,pins_tower _ _ _ hm,replica_marginal]

end Pin
end Visibility
