module
public import Visibility.ReplicaTest

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable (D : Dual L)

def sheet (hd : 0 < d) (g : L → ℝ) (k : ℕ) :=
  ∑ a : Fin k → L, |D (atom hd g a)|

def peaks (hd : 0 < d) (b r : ℝ) :=
  {x : ℝ | ∃ (k : ℕ) (g : L → ℝ), Box d b g ∧ x = sheet D hd g k / r^k}

def radius (hd : 0 < d) (b r : ℝ) := sSup (peaks D hd b r)

theorem sheet_nonneg (hd : 0 < d) (g : L → ℝ) (k : ℕ) : 0 ≤ sheet D hd g k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sheet_test (hd : 0 < d) (g : L → ℝ) {F : (Fin k → L) → ℝ}
    (hf : ∀ x, |F x| ≤ 1) : |D (listTest hd g F)| ≤ sheet D hd g k := by
  rw [listTest,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf x)

def opt (z : ℝ) : ℝ := if 0 ≤ z then 1 else -1

theorem opt_one (z : ℝ) : |opt z| ≤ 1 := by unfold opt;split <;> simp

theorem opt_abs (z : ℝ) : opt z*z = |z| := by
  unfold opt
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  · rw [neg_one_mul,abs_of_neg (by linarith)]

theorem sheet_eq (hd : 0 < d) (g : L → ℝ) (k : ℕ) :
    ∃ F : (Fin k → L) → ℝ, (∀ x, |F x| ≤ 1) ∧ sheet D hd g k = D (listTest hd g F) := by
  refine ⟨fun x => opt (D (atom hd g x)),fun _ => opt_one _,?_⟩
  simp only [sheet,listTest,map_sum,map_smul,smul_eq_mul,opt_abs]

theorem sheet_bound (hd : 0 < d) (hb : d ≤ b) (hg : Box d b g) (k : ℕ) :
    sheet D hd g k ≤ ‖D‖ * b := by
  obtain ⟨F,hf,he⟩ := sheet_eq D hd g k
  rw [he]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (D.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (listTest_norm hd (hd.le.trans hb) hg hf) (norm_nonneg _))

theorem peaks_bdd (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) :
    BddAbove (peaks D hd b r) := by
  refine ⟨‖D‖*b,?_⟩
  rintro _ ⟨k,g,hg,rfl⟩
  exact (div_le_self (sheet_nonneg D hd g k) (one_le_pow₀ hr)).trans (sheet_bound D hd hb hg k)

theorem sheet_peak (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hg : Box d b g) (k : ℕ) :
    sheet D hd g k ≤ radius D hd b r * r^k := by
  rw [← div_le_iff₀ (by positivity)]
  exact le_csSup (peaks_bdd D hd hb hr) ⟨k,g,hg,rfl⟩

theorem peaks_nonempty (hd : 0 < d) (hb : d ≤ b) (r : ℝ) :
    (peaks D hd b r).Nonempty :=
  ⟨_,0,fun _ => d,fun _ => ⟨le_rfl,hb⟩,rfl⟩

theorem radius_nonneg (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) :
    0 ≤ radius D hd b r := by
  have h := sheet_peak D hd hb hr (g := fun _ => d) (fun _ => ⟨le_rfl,hb⟩) 0
  rw [pow_zero,mul_one] at h
  exact (sheet_nonneg D hd _ 0).trans h

theorem radius_le (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    {A : ℝ} (h : ∀ (k : ℕ) (g : L → ℝ), Box d b g → sheet D hd g k ≤ A * r^k) :
    radius D hd b r ≤ A := by
  apply csSup_le (peaks_nonempty D hd hb r)
  rintro _ ⟨k,g,hg,rfl⟩
  exact (div_le_iff₀ (by positivity)).mpr (h k g hg)

end ReplicaMetric
end Visibility
