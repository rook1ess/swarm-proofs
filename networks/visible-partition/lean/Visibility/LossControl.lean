module
public import Visibility.ParamTemplate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
variable {X : Type*} [Fintype X] (P : FiniteLaw X) (A : Tables) (Y : X → Tables)
    {D m : ℕ} {ε : ℝ}

theorem distance_mean
    (hs : ∀ l ≤ 2*D, P.expect (fun x => |(Y x).single D l - A.single D l|) ≤ ε)
    (hp : ∀ l ≤ 2*D, ∀ j ≤ 2*D, P.expect (fun x => |(Y x).pairs D l j - A.pairs D l j|) ≤ ε) :
    P.expect (fun x => distance A (Y x) D) ≤ cardinal D * ε := by
  have hs' (l : Fin (2*D+1)) :
      P.expect (fun x => |A.single D l.val - (Y x).single D l.val|) ≤ ε := by
    simp_rw [abs_sub_comm (A.single _ _)]
    exact hs _ (Nat.le_of_lt_succ l.isLt)
  have hp' (l j : Fin (2*D+1)) :
      P.expect (fun x => |A.pairs D l.val j.val - (Y x).pairs D l.val j.val|) ≤ ε := by
    simp_rw [abs_sub_comm (A.pairs _ _ _)]
    exact hp _ (Nat.le_of_lt_succ l.isLt) _ (Nat.le_of_lt_succ j.isLt)
  simp only [distance,expect_add,expect_fintype_sum]
  apply (add_le_add (Finset.sum_le_sum (fun i _ => hs' i))
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hp' i j)))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,cardinal]
  ring

theorem dyadic (m : ℕ) :
    (∑ i ∈ Finset.range m, (1:ℝ)/2^(i+1)) = 1 - 1/2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    ring

theorem loss_mean (hε : 0 ≤ ε)
    (hs : ∀ D l, l ≤ 2*D → P.expect (fun x => |(Y x).single D l - A.single D l|) ≤ ε)
    (hp : ∀ D l, l ≤ 2*D → ∀ j ≤ 2*D,
      P.expect (fun x => |(Y x).pairs D l j - A.pairs D l j|) ≤ ε) :
    P.expect (fun x => loss A (Y x) m) ≤ ε := by
  simp only [loss,expect_sum,expect_div]
  calc
    _ ≤ ∑ D ∈ Finset.range (m+1), (1/2^(D+1))*ε := by
      refine Finset.sum_le_sum fun D _ => ?_
      apply (div_le_div_of_nonneg_right (distance_mean P A Y (hs D) (hp D)) (penalty_pos _).le).trans_eq
      have hd := cardinal_pos D
      unfold penalty
      field_simp
    _ ≤ ε := by
      rw [← Finset.sum_mul,dyadic]
      exact mul_le_of_le_one_left hε (sub_le_self _ (by positivity))

end RecoveryFit
end Visibility
