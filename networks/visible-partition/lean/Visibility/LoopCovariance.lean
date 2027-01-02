module
public import Visibility.PairLoop
public import Visibility.CycleStatistic

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Cycles DegreeTest Finset
variable {n k l : ℕ} {L : Type*} [Fintype L] {M : SBM L} {w : ℕ → ℝ} {b : ℝ}

def commonCost (b : ℝ) (k l : ℕ) :=
  ∑ s : Finset (Pos l), ((k:ℝ)+3)^s.card * b^((sᶜ).card+1)

theorem common_nonneg (hb : 0 ≤ b) (k l : ℕ) : 0 ≤ commonCost b k l :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem common_bound (x : Loop k n) (l : ℕ) (hn : 0 < (n : ℝ)) (hb : 0 ≤ b) :
    (∑ y ∈ shared x l, (b/n)^(((common x y)ᶜ).card+1)) ≤ commonCost b k l / n := by
  rw [← Finset.sum_fiberwise (shared x l) (common x),commonCost,Finset.sum_div]
  apply Finset.sum_le_sum
  intro s _
  let A := (shared x l).filter fun y => common x y = s
  have he : (∑ y ∈ A, (b/n)^(((common x y)ᶜ).card+1)) =
      (A.card:ℝ)*(b/n)^((sᶜ).card+1) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  rw [he]
  have hc : (A.card:ℝ) ≤ ((k:ℝ)+3)^s.card * (n:ℝ)^(sᶜ).card := by
    exact_mod_cast shared_count x s
  apply (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (b/n)^((sᶜ).card+1))).trans_eq
  rw [div_pow,pow_succ (n:ℝ)]
  field_simp

def rest (b : ℝ) (k l n : ℕ) :=
  commonCost b k l / n + b^(l+3)*pairError b (k+3) (l+3) n

theorem rest_nonneg (hb : 0 ≤ b) (k l n : ℕ) : 0 ≤ rest b k l n :=
  add_nonneg (div_nonneg (common_nonneg hb _ _) (Nat.cast_nonneg _))
    (mul_nonneg (pow_nonneg hb _) (pairError_nonneg hb _ _ _))

theorem cap_sum (hb : 0 ≤ b) (hn : 0 < (n:ℝ)) (k : ℕ) :
    Fintype.card (Loop k n)*cap b k n ≤ b^(k+3) := by
  simp only [Loop,Pos,Fintype.card_embedding_eq,Fintype.card_fin,cap,div_pow]
  have h := Cycles.fraction_le n (k+3) hn
  apply le_trans _ (mul_le_of_le_one_left (pow_nonneg hb _) h)
  unfold Cycles.fraction
  exact le_of_eq (by ring)

theorem joint_sum (hb : 0 ≤ b) (hn : 0 < (n:ℝ)) (k l : ℕ) :
    Fintype.card (Loop l n)*jointError b k l n ≤
      cap b k n * (b^(l+3)*pairError b (k+3) (l+3) n) := by
  unfold jointError
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (cap_sum hb hn l) (pairError_nonneg hb (k+3) (l+3) n))
    (cap_nonneg hb k n)]

theorem cov_weighted_row (h : Window M b n) (hw : UnitWeight w) (x : Loop k n) (l : ℕ) :
    ∑ y : Loop l n, (M.law n 1).covariance (term w x) (term w y) ≤
      (M.law n 1).expect (term (fun i => w i^2) x)*diag k l + cap b k n*rest b k l n := by
  apply (sum_le_sum (s := univ) (fun y _ => loop_cov h hw x y)).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_mem,univ_inter,
    Finset.sum_ite_mem,univ_inter,Finset.sum_const,Finset.sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,rest,mul_add,← add_assoc]
  apply add_le_add _ (joint_sum h.nonneg h.pos k l)
  apply add_le_add _ (mul_le_mul_of_nonneg_left (common_bound x l h.pos h.nonneg)
    (cap_nonneg h.nonneg _ _))
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (term_nonneg h hw.square x)
  unfold Cycles.diag
  exact_mod_cast contained_card x l

theorem loop_total (h : Window M b n) (hw : UnitWeight w) (k l : ℕ) :
    (M.law n 1).covariance (loops w k) (loops w l) ≤
      (M.law n 1).expect (loops (fun i => w i^2) k)*diag k l + b^(k+3)*rest b k l n := by
  have he : (M.law n 1).covariance (loops w k) (loops w l) =
      ∑ x : Loop k n, ∑ y : Loop l n, (M.law n 1).covariance (term w x) (term w y) := by
    unfold covariance loops
    simp only [Finset.sum_mul,Finset.mul_sum,FiniteLaw.expect_fintype_sum,
      Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_comm
  rw [he]
  apply (sum_le_sum fun x _ => cov_weighted_row h hw x l).trans
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← FiniteLaw.expect_fintype_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (cap_sum h.nonneg h.pos k) (rest_nonneg h.nonneg k l n))

end Weighted
end Visibility
