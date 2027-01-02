module
public import Visibility.MomentRadius
public import Visibility.SampleMotion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open Quadrature
abbrev Census (L : Type*) (k : ℕ) := L → Fin (k+1)

variable [DecidableEq L]

def census (x : Fin k → L) : Census L k :=
  fun a => ⟨histogram x a,by
    have h := Finset.single_le_sum (s := Finset.univ) (f := histogram x)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [histogram_sum,Fintype.card_fin] at h
    omega⟩

def bucket (z : Census L k) (x : Fin k → L) : ℝ := if census x = z then 1 else 0

theorem bucket_mem (z : Census L k) (x : Fin k → L) : |bucket z x| ≤ 1 := by
  unfold bucket;split <;> simp

theorem atom_census (hd : 0 < d) (g : L → ℝ) {x y : Fin k → L} (he : census x = census y) :
    atom hd g x = atom hd g y := by
  have hh : histogram x = histogram y :=
    funext fun a => congrArg Fin.val (congrFun he a)
  ext u
  change linearTest g u * (∏ i, ratio d g (x i) u) =
    linearTest g u * (∏ i, ratio d g (y i) u)
  rw [histogram_prod x (fun a => ratio d g a u),histogram_prod y (fun a => ratio d g a u),hh]

theorem bucket_abs (D : Dual L) (hd : 0 < d) (g : L → ℝ) (z : Census L k) :
    |D (listTest hd g (bucket z))| =
      ∑ x : Fin k → L, if census x = z then |D (atom hd g x)| else 0 := by
  simp only [listTest,bucket,map_sum,map_smul,smul_eq_mul,ite_mul,one_mul,zero_mul,
    ← Finset.sum_filter]
  let S := Finset.univ.filter (fun x : Fin k → L => census x = z)
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    have he (y) (hy : y ∈ S) : atom hd g y = atom hd g x :=
      atom_census hd g ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm)
    rw [Finset.sum_congr (s₁ := S) rfl (fun y hy => congrArg D (he y hy)),
      Finset.sum_congr (s₁ := S) rfl (fun y hy => congrArg abs (congrArg D (he y hy)))]
    rw [Finset.sum_const,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      Finset.sum_const,nsmul_eq_mul]
  · have hi : (Finset.univ.filter (fun x : Fin k → L => census x = z)) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp h
    rw [hi,Finset.sum_empty,Finset.sum_empty,abs_zero]

theorem sheet_census (D : Dual L) (hd : 0 < d) (g : L → ℝ) (k : ℕ) :
    sheet D hd g k =
      ∑ z : Census L k, |D (listTest hd g (bucket z))| := by
  simp only [bucket_abs]
  rw [Finset.sum_comm]
  simp [sheet]

end ReplicaMetric
end Visibility
