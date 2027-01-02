module
public import Visibility.MarkError
public import Visibility.StarDecoration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Cycles DegreeTest
variable {n : ℕ} {L : Type*} [Fintype L] {M : SBM L}
    {V : Finset (Fin n)} {w : ℕ → ℝ} {s : Finset (Edge n)} {b : ℝ}

def ideal (M : SBM L) (w : ℕ → ℝ) (s : Finset (Edge n)) (V : Finset (Fin n))
    (x : Labels n L) :=
  (∏ e ∈ s, M.rate 1 x e) * ∏ i ∈ V, rowMean M w (x i)

def nominal (M : SBM L) (w : ℕ → ℝ) (s : Finset (Edge n)) (V : Finset (Fin n)) :=
  (M.iid n).expect (ideal M w s V)

theorem edge_product (h : Window M b n) (s : Finset (Edge n)) (x : Labels n L) :
    (∏ e ∈ s, M.rate 1 x e) ∈ Set.Icc (0:ℝ) ((b/n)^s.card) :=
  ⟨Finset.prod_nonneg (fun e _ => ((h.sparse x).range e).1),
    (Finset.prod_le_prod₀ (fun e _ => ((h.sparse x).range e).1)
      (fun e _ => ((h.sparse x).range e).2)).trans_eq (Finset.prod_const _)⟩

theorem nominal_bound (h : Window M b n) (hw : UnitWeight w)
    (s : Finset (Edge n)) (V : Finset (Fin n)) :
    nominal M w s V ∈ Set.Icc (0:ℝ) ((b/n)^s.card) := by
  have hv (x : Labels n L) := bounded_prod (s := V) (fun i _ => row_unit hw M (x i))
  exact ⟨expect_nonneg _ fun x => mul_nonneg (edge_product h s x).1 (hv x).1,
    (expect_mono _ fun x =>
      (mul_le_of_le_one_right (edge_product h s x).1 (hv x).2).trans
        (edge_product h s x).2).trans_eq (expect_const _ _)⟩

theorem event_bound (h : Window M b n) (s : Finset (Edge n)) :
    (M.law n 1).expect (event s) ≤ (b/n)^s.card := by
  rw [Model.law,output_expect]
  apply le_trans _ ((M.iid n).expect_const _).le
  exact expect_mono _ fun x => (event_formula (h.sparse x).coin_ok s).trans_le
    (edge_product h s x).2

theorem adorned_bound (h : Window M b n) (hw : UnitWeight w)
    (s : Finset (Edge n)) (V : Finset (Fin n)) :
    (M.law n 1).expect (adorned w s V) ∈ Set.Icc (0:ℝ) ((b/n)^s.card) := by
  have hs (g : Graph n) : 0 ≤ event s g := by rw [event_eq];exact (hit_mem _ _).1
  exact ⟨expect_nonneg _ fun g => mul_nonneg (hs g) (decoration_unit hw V g).1,
    (expect_mono _ fun g => mul_le_of_le_one_right (hs g) (decoration_unit hw V g).2).trans
      (event_bound h s)⟩

theorem pattern_error (h : Window M b n) (hw : UnitWeight w) (hs : s ⊆ internal V) :
    |(M.law n 1).expect (adorned w s V) - nominal M w s V| ≤
      (b/n)^s.card * (V.card * markError b V.card n) := by
  rw [Model.law,output_expect,nominal,← expect_sub]
  apply (abs_expect_sum _ _).trans
  let err := fun (i : Fin n) (x : Labels n L) => |(M.channel 1 x).expect (mark w V i)-rowMean M w (x i)|
  have he (x : Labels n L) :
      |(M.channel 1 x).expect (adorned w s V)-ideal M w s V x| ≤
        (b/n)^s.card * ∑ i ∈ V, err i x := by
    have hp := edge_product h s x
    change |(coins (M.rate 1 x)).expect (adorned w s V)-_| ≤ _
    rw [adorned_mean (h.sparse x).coin_ok _ hs,ideal,← mul_sub,abs_mul,abs_of_nonneg hp.1]
    exact mul_le_mul hp.2 (product_diff
      (fun i => bounded_mean (coins (M.rate 1 x)) (f := mark w V i) (fun _ => hw _))
      (fun i => row_unit hw M (x i)) V) (abs_nonneg _) (hp.1.trans hp.2)
  apply (expect_mono _ he).trans
  rw [expect_mul_left,expect_sum]
  have hb := h.nonneg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.sum_le_sum (fun i _ => mark_error h hw V i)).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul])

end Weighted
end Visibility
