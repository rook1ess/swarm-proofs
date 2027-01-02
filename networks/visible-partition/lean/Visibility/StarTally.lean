module
public import Visibility.BernoulliSum
public import Visibility.EdgeCopies
public import Visibility.Isolation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Listing Real Function
variable {n : ℕ} {i : Fin n} {e : Edge n} {b : ℝ}

def star (i : Fin n) := Finset.univ.filter (touches i)

theorem degree_tally (g : Graph n) (i : Fin n) : degrees g i = tally (star i) g := by
  rw [degrees,used,Finset.sum_filter,tally,star,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  have h := e.property.ne
  unfold incidence touches
  split_ifs <;> simp_all

theorem star_sum (i : Fin n) (F : Fin n → Fin n → ℝ) (hs : ∀ i j, F i j = F j i) :
    ∑ e ∈ star i, F e.val.1 e.val.2 = ∑ j ∈ Finset.univ.erase i, F i j := by
  apply exp_injective
  rw [exp_sum,exp_sum,star,Finset.prod_filter]
  exact incident_product i (fun i j => exp (F i j)) (fun i j => by rw [hs i j])

theorem star_size (i : Fin n) : ((star i).card:ℝ) = (n:ℝ)-1 := by
  have he := star_sum i (fun _ _ => (1:ℝ)) (fun _ _ => rfl)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at he
  rw [he,Nat.cast_sub (Fin.pos i),Nat.cast_one]

theorem degree_fixed (h : ¬ touches i e) (g : Graph n) (u : Bool) :
    degrees (update g e u) i = degrees g i := by
  rw [degree_tally,degree_tally,tally_out (by simp [star,h])]

theorem degree_increment (h : touches i e) (g : Graph n) (u : Bool) :
    degrees (update g e u) i = (if u then 1 else 0) + tally ((star i).erase e) g := by
  have he : e ∈ star i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  rw [degree_tally,← tally_out (Finset.notMem_erase _ _) g u]
  unfold tally
  rw [← Finset.add_sum_erase (star i) _ he,update_self]

theorem degree_stable (g : Graph n) (e : Edge n) (u : Bool) (i : Fin n) :
    degrees (update g e u) i ≤ degrees g i + 1 := by
  by_cases h : touches i e
  · have hg := degree_increment h g (g e)
    rw [update_eq_self] at hg
    rw [degree_increment h,hg]
    split_ifs <;> omega
  rw [degree_fixed h]
  omega

end DegreeTest
end Visibility
