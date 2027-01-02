module
public import Visibility.AtomTangent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable (D : Dual L)

def entrySlope (hd : 0 < d) (g h : L → ℝ) (x : Fin k → L) :=
  relativeSum g h x * D (atom hd g x) +
    (1-(k:ℝ)) * ∑ a, (h a/g a)*D (atom hd g (Fin.cons (α := fun _ => L) a x))

theorem entry_deriv (hd : 0 < d) (g h : L → ℝ) (s : ℝ) (hg : Box d b (line g h s))
    (x : Fin k → L) :
    HasDerivAt (fun t => D (atom hd (line g h t) x))
      (entrySlope D hd (line g h s) h x) s := by
  have he := D.hasFDerivAt.comp_hasDerivAt s (atom_deriv hd g h s hg x)
  rw [tangent_eq hd hg] at he
  simp only [map_add,map_smul,map_sum,smul_eq_mul] at he
  exact he

def listSlope (hd : 0 < d) (g h : L → ℝ) (F : (Fin k → L) → ℝ) :=
  ∑ x, F x * entrySlope D hd g h x

theorem list_deriv (hd : 0 < d) (g h : L → ℝ) (s : ℝ) (hg : Box d b (line g h s))
    (F : (Fin k → L) → ℝ) :
    HasDerivAt (fun t => D (listTest hd (line g h t) F))
      (listSlope D hd (line g h s) h F) s := by
  simp only [listTest,map_sum,map_smul,smul_eq_mul,listSlope]
  exact HasDerivAt.fun_sum fun x _ => (entry_deriv D hd g h s hg x).const_mul _

theorem sheet_cons (hd : 0 < d) (g : L → ℝ) (k : ℕ) :
    (∑ x : Fin k → L, ∑ a, |D (atom hd g (Fin.cons (α := fun _ => L) a x))|) =
    sheet D hd g (k+1) := by
  let e := Fin.consEquiv (n := k) (fun _ => L)
  rw [sheet,← e.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem list_slope_bound (hd : 0 < d) (hg : Box d b g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hh : ∀ a, |h a| ≤ δ) {F : (Fin k → L) → ℝ} (hf : ∀ x, |F x| ≤ 1) :
    |listSlope D hd g h F| ≤ (k+1:ℝ)*(δ/d) * (sheet D hd g k + sheet D hd g (k+1)) := by
  have h₁ (a) : |h a/g a| ≤ δ/d := by
    rw [abs_div,abs_of_pos (hd.trans_le (hg a).1)]
    exact (div_le_div_of_nonneg_right (hh a) (hd.le.trans (hg a).1)).trans
      (div_le_div_of_nonneg_left hδ hd (hg a).1)
  let B := (k+1:ℝ)*(δ/d)
  have h₂ (x : Fin k → L) : |relativeSum g h x| ≤ B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum fun i _ => h₁ (x i)).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  have he (x : Fin k → L) : |F x*entrySlope D hd g h x| ≤
      B * (|D (atom hd g x)| +
        ∑ a, |D (atom hd g (Fin.cons (α := fun _ => L) a x))|) := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hf x)).trans
    rw [entrySlope,mul_add B]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply add_le_add (mul_le_mul_of_nonneg_right (h₂ x) (abs_nonneg _))
    have he : |1-(k:ℝ)| ≤ (k:ℝ)+1 := by
      apply abs_le.mpr;constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    unfold B
    rw [mul_assoc]
    apply mul_le_mul he _ (abs_nonneg _) (by positivity)
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun a _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h₁ a) (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun x _ => he x).trans_eq
  rw [← Finset.mul_sum,Finset.sum_add_distrib,sheet_cons]
  rfl

end ReplicaMetric
end Visibility
