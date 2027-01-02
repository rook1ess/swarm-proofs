module
public import Visibility.CycleLaw

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

namespace Cycles
open Finset

variable {n k l : ℕ} {L : Type*} [Fintype L] (M : SBM L) (t : ℝ)

theorem occurs_nonneg (x : Loop k n) :
    0 ≤ (M.law n t).expect (occurs x) := by
  apply FiniteLaw.expect_nonneg
  intro g
  rw [occurs,event_eq]
  exact (hit_mem _ _).1

theorem count_nonneg (k n : ℕ) :
    0 ≤ (M.law n t).expect (count k) := by
  unfold count
  rw [FiniteLaw.expect_fintype_sum]
  exact Finset.sum_nonneg fun _ _ => occurs_nonneg _ _ _

theorem event_add (hs : safe M t n 6) (s r : Finset (Edge n)) :
    (M.law n t).expect (event (s ∪ r)) ≤
      (M.law n t).expect (event s) * (6/n:ℝ)^(r \ s).card := by
  rw [event_law M t hs,event_law M t hs,← FiniteLaw.expect_mul_right]
  apply FiniteLaw.expect_mono
  intro x
  have hd : Disjoint s (r \ s) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  rw [← union_sdiff_self_eq_union,prod_union hd]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => (hs x _).1.1)
  exact (prod_le_prod₀ (fun _ _ => (hs x _).1.1) (fun _ _ => (hs x _).2)).trans_eq
    (prod_const _)

theorem pair_cov (hs : safe M t n 6) (hn : 6 ≤ (n : ℝ)) (x : Loop k n) (y : Loop l n) :
    (M.law n t).covariance (occurs x) (occurs y) ≤
      (M.law n t).expect (occurs x) *
        ((if y ∈ contained x l then 1 else 0) +
         (if y ∈ shared x l then (6/n:ℝ)^(((common x y)ᶜ).card+1) else 0)) := by
  have hp : (0:ℝ) < n := by linarith
  rw [covariance]
  by_cases hc : (common x y).Nonempty
  · apply le_trans (sub_le_self _
      (mul_nonneg (occurs_nonneg M t x) (occurs_nonneg M t y)))
    simp only [occurs,event_mul]
    apply (event_add M t hs _ _).trans
    apply mul_le_mul_of_nonneg_left _ (occurs_nonneg M t x)
    by_cases he : edges y ⊆ edges x
    · simp [contained,shared,he,sdiff_eq_empty_iff_subset.mpr he]
    · simp only [contained,shared,Finset.mem_filter,Finset.mem_univ,true_and,he,not_false_eq_true,
        and_true,↓reduceIte,zero_add]
      rw [ite_eq_left hc]
      exact pow_le_pow_of_le_one (by positivity) ((div_le_one hp).mpr hn) (new_edges hc he)
  · rw [separate M t hs x y hc,sub_self]
    apply mul_nonneg (occurs_nonneg M t x)
    split <;> split <;> positivity

def error (k l : ℕ) := ∑ s : Finset (Pos l), ((k:ℝ)+3)^s.card * 6^((sᶜ).card+1)

theorem error_nonneg (k l : ℕ) : 0 ≤ error k l :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem shared_bound (x : Loop k n) (l : ℕ) (hn : 0 < (n : ℝ)) :
    (∑ y ∈ shared x l, (6/n:ℝ)^(((common x y)ᶜ).card+1)) ≤ error k l / n := by
  rw [← Finset.sum_fiberwise (shared x l) (common x),error,Finset.sum_div]
  apply Finset.sum_le_sum
  intro s _
  let A := (shared x l).filter fun y => common x y = s
  have he : (∑ y ∈ A, (6/n:ℝ)^(((common x y)ᶜ).card+1)) =
      (A.card:ℝ)*(6/n:ℝ)^((sᶜ).card+1) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  rw [he]
  have hc : (A.card:ℝ) ≤ ((k:ℝ)+3)^s.card * (n:ℝ)^(sᶜ).card := by
    exact_mod_cast shared_count x s
  apply (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (6/n:ℝ)^((sᶜ).card+1))).trans_eq
  rw [div_pow,pow_succ (n:ℝ)]
  field_simp

def diag (k l : ℕ) : ℝ := if k = l then 2*((k:ℝ)+3) else 0

theorem cov_row (hs : safe M t n 6) (hn : 6 ≤ (n:ℝ)) (x : Loop k n) (l : ℕ) :
    (∑ y : Loop l n, (M.law n t).covariance (occurs x) (occurs y)) ≤
      (M.law n t).expect (occurs x) * (diag k l + error k l / n) := by
  apply (sum_le_sum (s := univ) (fun y _ => pair_cov M t hs hn x y)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_mem,univ_inter,
    Finset.sum_ite_mem,univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
  apply mul_le_mul_of_nonneg_left _ (occurs_nonneg _ _ _)
  apply add_le_add _ (shared_bound x l (by linarith))
  unfold diag
  exact_mod_cast contained_card x l

theorem cov_counts (hs : safe M t n 6) (hn : 6 ≤ (n:ℝ)) (k l : ℕ) :
    (M.law n t).covariance (count k) (count l) ≤
    (M.law n t).expect (count k) * (diag k l + error k l / n) := by
  have he : (M.law n t).covariance (count k) (count l) =
      ∑ x : Loop k n, ∑ y : Loop l n, (M.law n t).covariance (occurs x) (occurs y) := by
    unfold covariance count
    simp only [Finset.sum_mul,Finset.mul_sum,FiniteLaw.expect_fintype_sum,
      Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_comm
  rw [he]
  unfold count
  rw [FiniteLaw.expect_fintype_sum,Finset.sum_mul]
  exact sum_le_sum fun x _ => cov_row M t hs hn x l

end Cycles
end Visibility
