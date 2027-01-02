module

public import Astra.QuadraticSeparation

@[expose] public section
noncomputable section
namespace Astra.Grid
open FiniteLaw
variable (m : ℕ) [NeZero m]

def box (m : ℕ) := Finset.Icc (-(2*(m:ℤ))) (2*(m:ℤ))
def extended (m : ℕ) := Finset.Icc (-(4*(m:ℤ))) (4*(m:ℤ))
abbrev Node (m : ℕ) := ↥(box m)

def position (z : ℤ) := (z:ℝ)/(2*m)
def speed (z : ℤ) := 2 + position m z
def depth (z : ℤ) := max 0 (1-|position m z|)
def w (z : ℤ) := depth m z ^ 8
def Z := ∑ z ∈ box m, w m z

theorem one : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
theorem pos : 0 < (m:ℝ) := zero_lt_one.trans_le (one m)

omit [NeZero m] in
theorem depth_bound (z : ℤ) : depth m z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩

omit [NeZero m] in
theorem weight_nonneg (z : ℤ) : 0 ≤ w m z := pow_nonneg (depth_bound m z).1 _

theorem position_le {z : ℤ} (hz : z ∈ box m) : |position m z| ≤ 1 := by
  have hh : |z| ≤ 2*(m:ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz)
  have := pos m
  rw [position,abs_div,abs_of_pos (by positivity : 0 < 2*(m:ℝ)),div_le_one (by positivity)]
  exact_mod_cast hh

theorem speed_bound {z : ℤ} (hz : z ∈ box m) : speed m z ∈ Set.Icc (1:ℝ) 3 := by
  obtain ⟨h,g⟩ := abs_le.mp (position_le m hz)
  unfold speed; constructor <;> linarith

theorem outside {z : ℤ} (hz : z ∉ box m) : w m z = 0 := by
  have hh : 2*(m:ℤ) < |z| := lt_of_not_ge fun h => hz (Finset.mem_Icc.mpr (abs_le.mp h))
  have := pos m
  have he : 1 ≤ |position m z| := by
    rw [position,abs_div,abs_of_pos (by positivity : 0 < 2*(m:ℝ)),le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hh.le
  simp [w,depth,max_eq_left (sub_nonpos.mpr he)]

theorem sum_low : (m:ℝ) ≤ 256*Z m := by
  let T := Finset.Icc (0:ℤ) (m:ℤ)
  have ht : T ⊆ box m := fun z hz => by
    rw [Finset.mem_Icc] at hz
    rw [box,Finset.mem_Icc]
    omega
  have hv z (hz : z ∈ T) : (1:ℝ) ≤ 256*w m z := by
    have hh : |z| ≤ (m:ℤ) := by rw [Finset.mem_Icc] at hz; rw [abs_of_nonneg hz.1]; exact hz.2
    have := pos m
    have hu : |position m z| ≤ 1/2 := by
      rw [position,abs_div,abs_of_pos (by positivity : 0 < 2*(m:ℝ)),div_le_iff₀ (by positivity)]
      linarith [show |(z:ℝ)| ≤ (m:ℝ) by exact_mod_cast hh]
    have ha : 1/2 ≤ depth m z := le_max_of_le_right (by linarith)
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ha 8
    unfold w
    linarith
  rw [Z,Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg ht
    (fun i _ _ => mul_nonneg (by norm_num) (weight_nonneg m i)))
  apply le_trans _ (Finset.sum_le_sum hv)
  simp [T,Int.card_Icc]

theorem Z_pos : 0 < Z m := by linarith [pos m,sum_low m]

def law : FiniteLaw (Node m) where
  weight z := w m z.val/Z m
  nonneg z := div_nonneg (weight_nonneg _ _) (Z_pos _).le
  total := by
    change ∑ z : ↥(box m), w m z.val/Z m = 1
    erw [Finset.sum_attach (box m) (fun z => w m z/Z m),← Finset.sum_div]
    exact div_self (Z_pos m).ne'

end Astra.Grid
