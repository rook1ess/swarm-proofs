module
public import Visibility.GraphControl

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

variable [DecidableEq L] (p : FiniteLaw I) (U : I → X → L)
  {g : I → L → ℝ} {f : L → L → ℝ}

omit [DecidableEq L] [Fintype L] [Fintype I] in
theorem center_cov (g : I → L → ℝ) (i : I) (h : X → ℝ) :
    P.covariance (fun x => g i (U i x)) h =
      P.expect (fun x => centered U P g i x * h x) := by
  simp only [centered,sub_mul,expect_sub,expect_mul_left,covariance]

theorem single_cov (hg : ∀ i a, |g i a| ≤ B)
    {v : I → L → ℝ} (hv : ∀ i a, |v i a| ≤ B) :
    p.expect (fun i => p.expect (fun j =>
      P.covariance (fun x => g i (U i x)) (fun x => v j (U j x)) ^ 2)) ≤
    B^4*(Fintype.card L:ℝ)^2 * dependence p U P := by
  have h := two_centered p U P hg hv (Z := fun _ => 1) (c := 1) (fun _ => by simp)
  simp only [one_pow,one_mul,mul_one] at h
  simpa only [covariance_centered,centered] using h

def triple (g : I → L → ℝ) (f : L → L → ℝ) (a : L) (i j l : I) :=
  P.covariance (fun x => g l (U l x)) (fun x => indic (U i) a x * f a (U j x))

omit [Fintype L] [Fintype I] in
theorem split_triple (g : I → L → ℝ) (f : L → L → ℝ) (a : L) (i j l : I) :
    triple P U g f a i j l =
      P.expect (fun x => centered U P g l x * centered U P (fun _ b => if b=a then 1 else 0) i x *
        f a (U j x)) + P.expect (indic (U i) a)*
        P.covariance (fun x => g l (U l x)) (fun x => f a (U j x)) := by
  rw [triple,center_cov,center_cov,← expect_mul_left,← expect_add]
  apply expect_congr
  intro x
  unfold centered indic
  ring

theorem triple_average (hb : 1 ≤ B) (hg : ∀ i a, |g i a| ≤ B)
    (hf : ∀ a b, |f a b| ≤ B) (a : L) :
    p.expect (fun i => p.expect (fun j => p.expect fun l => triple P U g f a i j l ^ 2)) ≤
      4*B^2*(B^4*(Fintype.card L:ℝ)^2 * dependence p U P) := by
  let u : I → L → ℝ := fun _ b => if b=a then 1 else 0
  let v : I → L → ℝ := fun _ b => f a b
  let A := fun j l i => P.expect (fun x => centered U P g l x * centered U P u i x *
        f a (U j x))
  let G := fun l j => P.covariance (fun x => g l (U l x)) (fun x => v j (U j x))
  have hu (_ : I) (c : L) : |if c=a then (1:ℝ) else 0| ≤ B := by split <;> simp <;> linarith
  have he (i j l) : triple P U g f a i j l ^ 2 ≤ 2*(A j l i)^2+2*B^2*(G l j)^2 := by
    rw [split_triple]
    exact add_square (abs_expect_le _ fun x => hu i (U i x))
  apply (expect_mono p fun i => expect_mono p fun j => expect_mono p (he i j)).trans
  simp only [expect_add,expect_mul_left,expect_const]
  let D := B^4*(Fintype.card L:ℝ)^2 * dependence p U P
  have h₁ (j : I) : p.expect (fun i => p.expect fun l => A j l i ^ 2) ≤ B^2*D := by
    rw [swap_expect]
    exact two_centered p U P hg hu (fun x => hf a (U j x))
  have h₂ : p.expect (fun j => p.expect fun l => (G l j)^2) ≤ D := by
    rw [swap_expect];exact single_cov P p U hg (fun _ b => hf a b)
  have h₃ := (expect_mono p h₁).trans_eq (p.expect_const _)
  rw [swap_expect p p (fun j i => p.expect fun l => A j l i ^ 2)] at h₃
  exact (add_le_add (mul_le_mul_of_nonneg_left h₃ zero_le_two)
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*B^2))).trans_eq (by unfold D;ring)

end MarkFlow
end Visibility
