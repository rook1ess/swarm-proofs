module
public import Visibility.BridgeError
public import Visibility.DisjointIdeal

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Cycles DegreeTest
variable {n : ℕ} {U V : Finset (Fin n)} {s t : Finset (Edge n)}
    {L : Type*} [Fintype L] {M : SBM L} {w : ℕ → ℝ} {b : ℝ}

def meanError (b : ℝ) (k n : ℕ) := k * markError b k n
def pairError (b : ℝ) (k l n : ℕ) :=
  meanError b (k+l) n + ((k:ℝ)+l)^2*(b/n) + (meanError b k n + meanError b l n)

theorem pairError_nonneg (hb : 0 ≤ b) (k l n : ℕ) : 0 ≤ pairError b k l n := by
  unfold pairError meanError markError
  positivity

theorem scalar_cov {a a' b b' A B x y : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) A) (hb : b' ∈ Set.Icc (0:ℝ) B)
    (hx : |a-a'| ≤ A*x) (hy : |b-b'| ≤ B*y) : a'*b'-a*b ≤ A*B*(x+y) := by
  rw [show a'*b'-a*b = (a'-a)*b' + a*(b'-b) by ring]
  have hh := (le_abs_self (a'-a)).trans ((abs_sub_comm a' a).trans_le hx)
  have hk := (le_abs_self (b'-b)).trans ((abs_sub_comm b' b).trans_le hy)
  apply (add_le_add (mul_le_mul hh hb.2 hb.1 ((abs_nonneg _).trans hx))
    (mul_le_mul_of_nonneg_left hk ha.1)).trans
  linarith only [mul_le_mul_of_nonneg_right ha.2 ((abs_nonneg _).trans hy)]

theorem separated_cov (h : Window M b n) (hw : UnitWeight w) (hd : Disjoint U V)
    (hs : s ⊆ internal U) (ht : t ⊆ internal V) :
    (M.law n 1).covariance (adorned w s U) (adorned w t V) ≤
      (b/n)^s.card*(b/n)^t.card*pairError b U.card V.card n := by
  have he := bridge_error h hw hd hs ht
  have hp := (abs_le.mp (pattern_error h hw (internal_union hs ht))).2
  have hc := scalar_cov (adorned_bound h hw s U) (nominal_bound h hw t V)
    (pattern_error h hw hs) (pattern_error h hw ht)
  rw [nominal_union M w hd hs ht] at hp
  rw [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint (disjoint_edges hd hs ht),
    pow_add] at he hp
  rw [Nat.cast_add] at he
  rw [covariance,pairError]
  unfold meanError
  linarith only [he,hp,hc]

end Weighted
end Visibility
