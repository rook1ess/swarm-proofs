module
public import Visibility.HiddenModes

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace LocalMoment
open Real Huber Truncation
variable {L I C : Type*} [Fintype L] [Fintype I] [Fintype C]
   {P : FiniteLaw L} {f : I → L → ℝ} {M : SBM L} {N : SBM C}
   {n : ℕ} {t d A B δ ε : ℝ}

def interaction (D : L → L → ℝ) (x y : Labels n L) (i j : Fin n) :=
  D (x i) (x j) * D (y i) (y j)

omit [Fintype L] in
theorem expand_pair {D : L → L → ℝ} {e : I → ℝ}
    (hd : ∀ a b, D a b = ∑ i, f i a*e i*f i b)
    (x y : Labels n L) (i j : Fin n) :
    interaction D x y i j =
      ∑ z : I × I, (e z.1*e z.2) *
        (paired f (x i,y i) z * paired f (x j,y j) z) := by
  rw [interaction,hd,hd,Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by simp only [paired];ring

omit [Fintype L] in
theorem total_interaction {D : L → L → ℝ} {e : I → ℝ}
    (hd : ∀ a b, D a b = ∑ i, f i a*e i*f i b)
    (x y : Labels n L) :
    (∑ i, ∑ j, interaction D x y i j) =
      ∑ z : I × I, (e z.1 * e z.2) * (block f x y z)^2 := by
  let Z := fun z i => paired f (x i,y i) z
  have he (i) : (∑ j, interaction D x y i j) =
      ∑ z : I × I, (e z.1 * e z.2) * (Z z i * block f x y z) := by
    simp_rw [expand_pair hd]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by
      simp only [block,walk,Finset.sum_apply,Z,Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [block,walk,Finset.sum_apply,Z,sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype L] in
theorem quadratic_interaction {D : L → L → ℝ} {e : I → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ a b, D a b = ∑ i, f i a*e i*f i b)
    (he : ∀ i, r*e i^2 ≤ d) (x y : Labels n L) :
    (∑ i, ∑ j, interaction D x y i j) ≤ d/r*normSq (block f x y) := by
  rw [total_interaction hd,normSq,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [le_div_iff₀ hr]
  nlinarith only [he z.1,he z.2,mul_nonneg hr.le (sq_nonneg (e z.1 - e z.2))]

omit [Fintype L] in
theorem edge_interaction {D : L → L → ℝ} {e : I → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ a b, D a b = ∑ i, f i a*e i*f i b)
    (he : ∀ i, r*e i^2 ≤ d) (hu : ∀ a, |D a a| ≤ B) (x y : Labels n L) :
    (∑ l : Edge n, interaction D x y l.val.1 l.val.2) ≤
      (d/r*normSq (block f x y)+n*B^2)/2 := by
  have hs (a b) : D a b = D b a := by
    rw [hd,hd]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hh := quadratic_interaction hr hd he x y
  rw [edge_sum _ (fun i j => by
    rw [interaction,interaction,hs (x i) (x j),hs (y i) (y j)])] at hh
  have hl : ∑ _i : Fin n, -(B^2) ≤ ∑ i, interaction D x y i i := by
    apply Finset.sum_le_sum
    intro i _
    apply neg_le.mpr
    apply le_trans (neg_le_abs _)
    rw [interaction,abs_mul,sq]
    exact mul_le_mul (hu _) (hu _) (abs_nonneg _) ((abs_nonneg _).trans (hu (x i)))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  linarith only [hh,hl]

end LocalMoment
end Visibility
