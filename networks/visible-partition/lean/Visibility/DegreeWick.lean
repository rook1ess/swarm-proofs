module
public import Visibility.SlotDegree
public import Visibility.GaussianRule
public import Visibility.GaussianRadial

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Complex
variable {I X D J Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] [Fintype J] [Fintype Y]
    {P : FiniteLaw J} {Z : J → ℝ} {N : ℕ}

def shapePower (Z : J → ℝ) (d : X → ℕ) (v : X → D → ℂ) (r : D → J) :=
  ∏ a, form Z (v a) r ^ d a

theorem wick_degree (h : NormalMoments P Z N) (d : X → ℕ)
    (hn : 2*Fintype.card I ≤ N) (v : X → D → ℂ) :
    (pairs (Fintype.card I):ℂ) * (∑ x ∈ assignments (Slots I) d,
      contractions Finset.univ v x) =
      (assignments (Slots I) d).card * avg (iid P D) (shapePower Z d v) := by
  have ht := wick_sum h v (Finset.univ : Finset I) (by simpa using hn) _
    (stable_degree d _)
  rw [Finset.card_univ,compatible_sum,compatible_sum] at ht
  rw [← ht,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => avg_congr _ fun r => ?_
  have hd := (Finset.mem_filter.mp hx).2
  have he : slots (Finset.univ : Finset I) = Finset.univ := by
    ext i; simp [slots]
  rw [forms,he]
  exact (histogram_prod x (fun a => form Z (v a) r)).trans (by rw [hd];rfl)

def pairedWeight (K : X → X → ℝ) (x : Slots I → X) :=
  ∏ i, K (x (i,false)) (x (i,true))

theorem degree_domination (h : NormalMoments P Z N) (d : X → ℕ)
    (hn : 2*Fintype.card I ≤ N) (q : FiniteLaw Y) (v : Y → X → D → ℂ)
    (K : Y → X → X → ℝ) (hv : ∀ y i j, pairing (v y i) (v y j) = K y i j)
    (T : (D → J) → ℝ) (ht : ∀ r, ‖avg q (fun y => shapePower Z d (v y) r)‖ ≤ T r)
    {B : ℝ} (hb : (iid P D).expect T ≤ B * pairs (Fintype.card I)) :
    (∑ x ∈ assignments (Slots I) d, q.expect (fun y => pairedWeight (K y) x)) ≤
      (assignments (Slots I) d).card * B := by
  let S := assignments (Slots I) d
  let m := Fintype.card I
  let a := ∑ x ∈ S, q.expect (fun y => pairedWeight (K y) x)
  let M := iid P D
  let H := fun r => avg q (fun y => shapePower Z d (v y) r)
  have he : ((pairs m*a:ℝ):ℂ) = S.card * avg M H := by
    have hx := avg_congr q (fun y => wick_degree h d hn (v y))
    rw [avg_mul,avg_mul,avg_swap q (iid P D) (fun y => shapePower Z d (v y))] at hx
    have he (x : Slots I → X) (y) :
        contractions Finset.univ (v y) x = (pairedWeight (K y) x:ℂ) := by
      simp only [pairedWeight,contractions,hv,ofReal_prod]
    rw [avg_sum q _ (fun x y => contractions Finset.univ (v y) x)] at hx
    simp only [he,avg_real,← ofReal_sum,← ofReal_mul] at hx
    exact hx
  have ha : pairs m*a ≤ S.card * (B*pairs m) := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs,← norm_real,he,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      ((avg_norm _ _).trans ((expect_mono _ ht).trans hb)) (Nat.cast_nonneg _)
  change a ≤ S.card * B
  exact (mul_le_mul_iff_right₀ (pairs_pos m)).mp (ha.trans_eq (by ring))

end Quadrature
end Visibility
