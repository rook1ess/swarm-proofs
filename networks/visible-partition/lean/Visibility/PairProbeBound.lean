module
public import Visibility.MarkCovariance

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

omit [Fintype I] in
theorem pair_covariance (g : I → L → ℝ) (f : L → L → ℝ) (i j l : I) :
    P.covariance (fun x => g l (U l x)) (fun x => f (U i x) (U j x)) =
      ∑ a, triple P U g f a i j l := by
  simp only [triple,center_cov,← expect_fintype_sum]
  apply expect_congr
  intro x
  simp [indic]

def pairConstant (B q : ℝ) := q*(q*(4*B^2*(B^4*q^2)))

theorem pair_probe (hb : 1 ≤ B) (hg : ∀ i a, |g i a| ≤ B) (hf : ∀ a b, |f a b| ≤ B) :
    p.expect (fun i => p.expect fun j => p.expect fun l =>
      P.covariance (fun x => g l (U l x)) (fun x => f (U i x) (U j x)) ^ 2) ≤
    pairConstant B (Fintype.card L) * dependence p U P := by
  have he (i j l) :
      P.covariance (fun x => g l (U l x)) (fun x => f (U i x) (U j x)) ^ 2 ≤
      (Fintype.card L:ℝ)* ∑ a, triple P U g f a i j l ^ 2 := by
    rw [pair_covariance]
    apply (sq_le_sq.mpr ((Finset.abs_sum_le_sum_abs _ _).trans (le_abs_self _))).trans
    exact abs_sum_bound _
  apply (expect_mono p fun i => expect_mono p fun j => expect_mono p (he i j)).trans
  simp only [expect_mul_left,expect_fintype_sum]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    triple_average P p U hb hg hf a) (Nat.cast_nonneg (Fintype.card L))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pairConstant]
  ring

theorem edge_probe [NeZero n] (Q : FiniteLaw (Labels n L)) (hb : 1 ≤ B)
    {v : L → ℝ} (hv : ∀ a, |v a| ≤ B) (hf : ∀ a b, |f a b| ≤ B)
    (hs : ∀ a b, f a b = f b a) :
    (∑ e : Edge n, (uniform (Fin n)).expect fun l =>
      Q.covariance (fun x => v (x l)) (fun x => f (x e.val.1) (x e.val.2))^2) ≤
      (n:ℝ)^2*(pairConstant B (Fintype.card L)*Side.burden Q) := by
  let p := uniform (Fin n)
  let A := fun i j => p.expect fun l =>
    Q.covariance (fun x => v (x l)) (fun x => f (x i) (x j))^2
  have he (i j) : A i j = A j i := by
    have h : (fun x : Labels n L => f (x i) (x j)) = fun x => f (x j) (x i) :=
      funext fun _ => hs _ _
    unfold A;rw [h]
  have hn (i j) : 0 ≤ A i j := expect_nonneg _ fun _ => sq_nonneg _
  have hu : p.expect (fun i => p.expect fun j => A i j) ≤
      pairConstant B (Fintype.card L)*Side.burden Q :=
    pair_probe Q p (SBM.labelsAt n) hb (fun _ => hv) hf
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h' : 0 ≤ ∑ e : Edge n, A e.val.1 e.val.2 := Finset.sum_nonneg fun _ _ => hn _ _
  have h'' : 0 ≤ ∑ i, A i i := Finset.sum_nonneg fun _ _ => hn _ _
  simp only [p,expect_uniform,Fintype.card_fin,← Finset.sum_div] at hu
  rw [edge_sum A he,div_le_iff₀ hp,div_le_iff₀ hp] at hu
  change (∑ e : Edge n, A e.val.1 e.val.2) ≤ _
  linarith only [h',h'',hu]

end MarkFlow
end Visibility
