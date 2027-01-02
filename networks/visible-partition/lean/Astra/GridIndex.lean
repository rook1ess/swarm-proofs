module

public import Astra.GridGap

@[expose] public section
noncomputable section
namespace Astra.Grid
open FiniteLaw

variable (m j : ℕ) [NeZero m] {k : ℕ} {z : ℤ}

def time (z : ℤ) := (j:ℝ)*speed m z
def index (z : ℤ) := ⌊time m j z⌋₊
def frac (z : ℤ) := time m j z-index m j z

theorem time_bounds (hz : z ∈ box m) : time m j z ∈ Set.Icc (j:ℝ) (3*j) := by
  obtain ⟨h,h'⟩ := speed_bound m hz
  exact ⟨le_mul_of_one_le_right (Nat.cast_nonneg _) h,
    (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)⟩

theorem index_bounds (hz : z ∈ box m) : index m j z ∈ Set.Icc j (3*j) := by
  have ht := time_bounds m j hz
  exact ⟨Nat.le_floor ht.1,Nat.floor_le_of_le (by push_cast;exact ht.2)⟩

theorem frac_bounds (hz : z ∈ box m) : frac m j z ∈ Set.Icc (0:ℝ) 1 := by
  have ht := (Nat.cast_nonneg j).trans (time_bounds m j hz).1
  exact ⟨sub_nonneg.mpr (Nat.floor_le ht),sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le⟩

omit [NeZero m] in
theorem index_mono : Monotone (index m j) := by
  intro x y h
  apply Nat.floor_mono
  unfold time speed position
  gcongr

theorem index_shift (hj : 0 < j) (hm : j ≤ m) (k : ℕ) :
    ∃ a : ℤ, 0 ≤ a ∧ |(a:ℝ)| ≤ (3*k/j)*m ∧
      ∀ z ∈ box m, index m j (z-a) ≤ index m j z-k ∧
        index m j z+k ≤ index m j (z+a) := by
  have ht : 0 < (j:ℝ) := by positivity
  have hp := pos m
  by_cases hk : k = 0
  · subst k; exact ⟨0,le_rfl,by simp,fun _ _ => by simp⟩
  let a := ⌈2*(m:ℝ)*k/j⌉₊
  have ha : 2*(m:ℝ)*k/j ≤ a := Nat.le_ceil _
  have hb : (a:ℝ) < 2*(m:ℝ)*k/j+1 := Nat.ceil_lt_add_one (by positivity)
  have hd : (j:ℝ) ≤ (m:ℝ)*k := by
    have hx : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    exact le_trans (by exact_mod_cast hm) (le_mul_of_one_le_right hp.le hx)
  refine ⟨a,by omega,?_,fun z hz => ?_⟩
  · rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),div_mul_eq_mul_div,le_div_iff₀ ht]
    have hh := (lt_div_iff₀ ht).mp (show (a:ℝ)-1 < 2*m*k/j by linarith)
    linarith only [hh,hd]
  have hc : (k:ℝ) ≤ j*((a:ℝ)/(2*m)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ ht).mp ha]
  have hx : time m j (z-a) ≤ time m j z-k := by
    simp only [time,speed,position,Int.cast_sub,Int.cast_natCast,sub_div]
    linarith only [hc]
  have hy : time m j z+k ≤ time m j (z+a) := by
    simp only [time,speed,position,Int.cast_add,Int.cast_natCast,add_div]
    linarith only [hc]
  have h₁ := (Nat.cast_nonneg j).trans (time_bounds m j hz).1
  constructor
  · apply le_trans (Nat.floor_mono hx)
    rw [Nat.floor_sub_natCast]
    exact le_rfl
  · apply Nat.le_floor
    rw [Nat.cast_add]
    exact (add_le_add (Nat.floor_le h₁) le_rfl).trans hy

end Astra.Grid
