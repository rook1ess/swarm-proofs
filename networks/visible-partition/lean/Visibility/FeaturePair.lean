module
public import Visibility.HuberWalk
public import Visibility.TruncatedGraph

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace LocalMoment
open Real Huber Truncation
variable {L I C : Type*} [Fintype L] [Fintype I] [Fintype C]
   {P : FiniteLaw L} {f : I → L → ℝ} {M : SBM L} {N : SBM C}
   {n : ℕ} {t d A B δ ε : ℝ}

def paired (f : I → L → ℝ) (x : L × L) (i : I × I) := f i.1 x.1 * f i.2 x.2
def block (f : I → L → ℝ) (x y : Labels n L) :=
  walk (paired f) Finset.univ (fun j => (x j,y j))

omit [Fintype I] in
theorem paired_features (hf : Features P (fun x i => f i x)) :
    Features (P.bind fun _ => P) (paired f) := by
  have hdiag (i : I) : P.expect (fun x => f i x ^ 2) ≤ 1 := hf.diagonal i
  have hc (i j : I) (hne : i ≠ j) : P.expect (fun x => f i x*f j x) = 0 := hf.orthogonal i j hne
  constructor
  · intro i
    rw [expect_bind]
    have h0 : P.expect (fun x => f i.2 x) = 0 := hf.centered i.2
    simp only [paired,expect_mul_left,h0,mul_zero,expect_const]
  · intro i
    rw [expect_bind]
    simp only [paired,mul_pow,expect_mul_left,expect_mul_right]
    exact (mul_le_of_le_one_right (expect_nonneg _ fun _ => sq_nonneg _) (hdiag i.2)).trans
      (hdiag i.1)
  intro i j hij
  have he (z : L × L) : paired f z i * paired f z j =
      f i.1 z.1*f j.1 z.1 * (f i.2 z.2*f j.2 z.2) := by unfold paired;ring
  simp only [he,expect_bind,expect_mul_left,expect_mul_right]
  by_cases h : i.1 = j.1
  · rw [hc _ _ (show i.2 ≠ j.2 from fun h' => hij (Prod.ext h h')),mul_zero]
  rw [hc _ _ h,zero_mul]

omit [Fintype L] [Fintype I] in
theorem block_eq (f : I → L → ℝ) (x y : Labels n L) (a j : I) :
    block f x y (a,j) = ∑ i, f a (x i)*f j (y i) := by
  simp only [block,walk,Finset.sum_apply,paired]

def good (f : I → L → ℝ) (δ : ℝ) (n : ℕ) (x y : Labels n L) :=
  ∀ i, |block f x y i| ≤ δ*n

omit [Fintype L] [Fintype I] in
theorem excess_iff (hn : 0 < (n:ℝ)) (x y : Labels n L) :
    SBM.excess (fun i : I × I => f i.1) (fun i => f i.2) δ n x y ↔ ¬ good f δ n x y := by
  simp only [SBM.excess,good,not_forall,not_le,crossOverlap,abs_div,
    abs_of_pos hn,lt_div_iff₀ hn,Prod.exists,block_eq]

theorem paired_exponential (hf : Features P (fun x i => f i x)) (hA : 1 < A) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 0 < (n:ℝ) →
      twice (pi fun _ : Fin n => P) (fun x y =>
        exp (cost (δ*n) (block f x y)/(2*(A*n)))) ≤ C := by
  obtain ⟨r,c,hr,hc,he⟩ := uniform_bound (paired_features hf) hA
  refine ⟨r,c,hr,hc,fun n hn => ?_⟩
  have h := he n hn
  rw [expect_paired (fun _ : Fin n => P) (fun _ _ => P)] at h
  exact h

end LocalMoment
end Visibility
