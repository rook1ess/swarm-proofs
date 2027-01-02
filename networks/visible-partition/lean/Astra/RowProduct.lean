module

public import Astra.LabelVariance
public import Astra.Enriched

@[expose] public section
noncomputable section
namespace Astra.Signal
open Function FiniteLaw

variable {I E : Type*} [Fintype I]

def rowNorm (f : I → ℝ) := 1 + ∑ i, |f i-1|

theorem row_mul (f g : I → ℝ) :
    rowNorm (fun i => f i*g i) ≤ rowNorm f * rowNorm g := by
  have hh (i : I) : |f i*g i-1| ≤ |f i-1| + |g i-1| + |f i-1| *(∑ j, |g j-1|) := by
    have he : f i*g i-1 = ((f i-1)+(g i-1))+(f i-1)*(g i-1) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (abs_add_le _ _) (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => |g j-1|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)) (abs_nonneg _))
  apply (add_le_add le_rfl (Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i)).trans
  simp only [rowNorm,Finset.sum_add_distrib,← Finset.sum_mul]
  exact le_of_eq (by ring)

theorem row_prod (s : Finset E) (f : E → I → ℝ) (b : E → ℝ)
    (hf : ∀ e, rowNorm (f e) ≤ Real.exp (b e)) :
    rowNorm (fun i => ∏ e ∈ s, f e i) ≤ Real.exp (∑ e ∈ s, b e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rowNorm]
  | @insert e s he ih =>
    simp only [Finset.prod_insert he,Finset.sum_insert he,Real.exp_add]
    apply (row_mul _ _).trans
    exact mul_le_mul (hf e) ih (by unfold rowNorm; positivity) (Real.exp_pos _).le

variable {X Y Z : Type*} [Fintype Y] [Fintype Z] (K : Signal X Y)

theorem cross_copies (k : ℕ) (x u v : X) :
    (K.copies k).cross x u v = ∏ _ : Fin k, K.cross x u v := by
  unfold cross
  rw [copies_send]
  have h (y : Fin k → Y) : (K.copies k).ratio x u y*(K.copies k).ratio x v y =
      ∏ i, K.ratio x u (y i)*K.ratio x v (y i) := by
    simp only [ratio,copies,Finset.prod_mul_distrib,Finset.prod_div_distrib]
  simp only [h]
  exact expect_pi_product _ (fun _ y => K.ratio x u y*K.ratio x v y)

variable [DecidableEq I] {L : Type*} {A : Signal (I → L) Y} {R : Signal (I → L) Z}
    {b c : ℝ}

def ExpRow (K : Signal (I → L) Y) (b : ℝ) :=
  ∀ (x : I → L) (a : L) i, rowNorm (fun j =>
    K.cross x (update x i a) (update x j a)) ≤ Real.exp b

theorem ExpRow.both (h : A.ExpRow b) (h' : R.ExpRow c) : (A.both R).ExpRow (b+c) := by
  intro x a i
  simp only [cross_both, Real.exp_add]
  apply (row_mul _ _).trans
  exact mul_le_mul (h x a i) (h' x a i) (by unfold rowNorm; positivity) (Real.exp_pos _).le

theorem ExpRow.copies (h : A.ExpRow b) (k : ℕ) : (A.copies k).ExpRow (k*b) := by
  intro x a i
  simp only [cross_copies]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using!
    row_prod Finset.univ (fun (_ : Fin k) j => A.cross x (update x i a) (update x j a))
      (fun _ => b) (fun _ => h x a i)

theorem expRow_empty : (empty (I → L)).ExpRow 0 := by
  intro x a i
  simp [rowNorm,cross,ratio,empty]

theorem ExpRow.variance [Fintype L] (h : A.ExpRow b) (hb : 0 ≤ b)
    (q : FiniteLaw L) (f : Y → ℝ) :
    let p := pi (fun _ : I => q)
    (p.output A.send).covariance f f ≤ Real.exp b*p.expect (fun x => (A.send x).covariance f f) := by
  have hB : 0 ≤ Real.exp b-1 := sub_nonneg.mpr (Real.one_le_exp hb)
  have hr : A.RowBound (Real.exp b-1) := fun x a i => by
    rw [le_sub_iff_add_le, add_comm]
    exact h x a i
  simpa only [add_sub_cancel] using A.output_variance hB hr q f

end Astra.Signal
