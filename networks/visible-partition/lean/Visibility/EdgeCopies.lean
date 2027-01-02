module
public import Visibility.EdgeListing
public import Visibility.DegreeWick

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Quadrature
variable {n m : ℕ}

def edgesProd (g : Graph n) (K : Fin n → Fin n → ℝ) :=
  ∏ e ∈ used g, K e.val.1 e.val.2

theorem degree_encode (p : Copies n m) : histogram (encode p) = degrees p.1.val := by
  ext v
  rw [degrees,← Finset.sum_coe_sort,← Equiv.sum_comp (arrange p.1 p.2.1),
    histogram,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  change _ = incidence v (listed p.1 p.2.1 i)
  rcases Bool.eq_false_or_eq_true (p.2.2 i) with h|h <;>
    simp [encode,h,endpoint,incidence,add_comm]

theorem product_encode (p : Copies n m) {K : Fin n → Fin n → ℝ} (hk : ∀ i j, K i j = K j i) :
    pairedWeight K (encode p) = edgesProd p.1.val K := by
  rw [edgesProd,← Finset.prod_coe_sort,← Equiv.prod_comp (arrange p.1 p.2.1),pairedWeight]
  apply Finset.prod_congr rfl
  intro i _
  change _ = K (listed p.1 p.2.1 i).val.1 (listed p.1 p.2.1 i).val.2
  rcases Bool.eq_false_or_eq_true (p.2.2 i) with h|h <;>
    simp [encode,endpoint,h,hk]

theorem degree_sum (g : Graph n) : ∑ i, degrees g i = 2*count g := by
  let p : Copies n (count g) := (⟨g,rfl⟩,Equiv.refl _,fun _ => false)
  have hd : histogram (encode p) = degrees g := degree_encode p
  rw [← hd,histogram_sum]
  simp [Slots,mul_comm]

theorem degree_prod (g : Graph n) (f : Fin n → ℝ) :
    edgesProd g (fun i j => f i * f j) = ∏ i, f i ^ degrees g i := by
  let p : Copies n (count g) := (⟨g,rfl⟩,Equiv.refl _,fun _ => false)
  have hd : histogram (encode p) = degrees g := degree_encode p
  have hp : pairedWeight (fun i j => f i*f j) (encode p) = edgesProd g (fun i j => f i*f j) :=
    product_encode p (fun _ _ => mul_comm _ _)
  rw [← hd,← histogram_prod,Fintype.prod_prod_type,← hp,pairedWeight]
  exact Finset.prod_congr rfl fun _ _ => by rw [Fintype.prod_bool,mul_comm]

def multiplicity (m : ℕ) : ℝ := 2^m * m.factorial

theorem copies_sum (F : Graph n → ℝ) (m : ℕ) :
    (∑ p : Copies n m, F p.1.val) =
      multiplicity m * ∑ g : Fixed n m, F g.val := by
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Ordering,Direction,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,multiplicity,← Finset.mul_sum]
  ring

theorem assignment_bound {F : Graph n → ℝ} {H : Ends n m → ℝ}
    (hH : ∀ x, 0 ≤ H x) (he : ∀ p : Copies n m, F p.1.val = H (encode p)) :
    multiplicity m * (∑ g : Fixed n m, F g.val) ≤ ∑ x, H x := by
  rw [← copies_sum,Finset.sum_congr rfl (fun p _ => he p),
    ← Finset.sum_image (encode_injective n m).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hH i)

end Listing
end Visibility
