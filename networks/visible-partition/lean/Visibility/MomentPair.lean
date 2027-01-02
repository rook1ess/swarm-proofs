module
public import Visibility.MomentStability

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ScoreTest
variable {I J : Type*} [Fintype I] [Fintype J] {x : I → ℝ} {y : J → ℝ}
    {w : I → J → ℝ} {d ε : ℝ}

def mixedMoment (w : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) (k l : ℕ) :=
  moment (fun i => moment (w i) y l) x k

theorem block_bound (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1)
    (U : Finset I) (V : Finset J)
    (sx : ∀ a ∈ U, ∀ b ∉ U, d ≤ |x a-x b|)
    (sy : ∀ a ∈ V, ∀ b ∉ V, d ≤ |y a-y b|) (hε : 0 ≤ ε)
    (h : ∀ k, k ≤ Fintype.card I → ∀ l, l ≤ Fintype.card J → |mixedMoment w x y k l| ≤ ε) :
    |∑ i ∈ U, ∑ j ∈ V, w i j| ≤ (4/d)^Fintype.card J * ((4/d)^Fintype.card I * ε) := by
  rw [Finset.sum_comm]
  apply mass_bound hy hd hd' V sy (by positivity)
  intro l hl
  have he : moment (fun j => ∑ i ∈ U, w i j) y l = ∑ i ∈ U, moment (w i) y l := by
    unfold moment
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [he]
  exact mass_bound hx hd hd' U sx hε (fun k hk => h k hk l hl)

def combineMass (p : I → ℝ) (q : J → ℝ) : I ⊕ J → ℝ :=
  Sum.elim p (fun j => -q j)

def combineBlock (p : I → I → ℝ) (q : J → J → ℝ) : I ⊕ J → I ⊕ J → ℝ :=
  Sum.elim (fun i => Sum.elim (p i) (fun _ => 0))
    (fun j => Sum.elim (fun _ => 0) (fun r => -q j r))

theorem combined_moment (p : I → ℝ) (q : J → ℝ) (x : I → ℝ) (y : J → ℝ) (k : ℕ) :
    moment (combineMass p q) (Sum.elim x y) k = moment p x k - moment q y k := by
  rw [moment,Fintype.sum_sum_type]
  simp [combineMass,moment,sub_eq_add_neg]

theorem combined_mixed (p : I → I → ℝ) (q : J → J → ℝ) (x : I → ℝ) (y : J → ℝ) (k l : ℕ) :
    mixedMoment (combineBlock p q) (Sum.elim x y) (Sum.elim x y) k l =
      mixedMoment p x x k l - mixedMoment q y y k l := by
  unfold mixedMoment moment
  simp [Fintype.sum_sum_type,combineBlock,sub_eq_add_neg]

end ScoreTest
end Visibility
