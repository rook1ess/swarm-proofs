module
public import Visibility.NoisyBit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoisyBit
open Pin Real

variable {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y] {n : ℕ}
  {α β u p t ε B : ℝ} {f : L → ℝ}

omit [Fintype L] in
theorem Allowed.thin (h : Allowed α f) (hp : p ∈ Set.Icc (0:ℝ) 1) : Allowed (p*α) f := by
  intro a
  rw [mul_assoc,abs_mul,abs_of_nonneg hp.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans (h a)

def branches (z : ℝ) (y : Bool) := if y then tilt z else tilt 0

theorem single_mix (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : |u| ≤ 1/2) :
    (coin p).output (branches u) = tilt (p*u) := by
  have h : |p*u| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg hp.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans hu
  apply weights_ext
  intro y
  change (coin p).expect (fun z => (branches u z).weight y) = _
  rw [coin_mean hp]
  simp only [branches,Bool.false_eq_true,↓reduceIte,tilt_weight hu,tilt_weight h,fair]
  ring

abbrev Bits (n : ℕ) := Fin n → Bool
def coins (p : ℝ) (n : ℕ) := pi fun _ : Fin n => coin p
def slots (z : Bits n) := Finset.univ.filter fun i => z i = true
def draw (α : ℝ) (f : L → ℝ) (z : Bits n) (x : Labels n L) :=
  pi fun i => branches (α*f (x i)) (z i)

omit [Fintype L] in
theorem local_draw (α : ℝ) (f : L → ℝ) (z : Bits n) :
    reads (slots z) (draw α f z) := by
  intro x y he
  unfold draw
  congr 1
  funext i
  cases hh : z i
  · simp [branches]
  · rw [he i (by simp [slots,hh])]

omit [Fintype L] in
theorem mix_formula (h : Allowed α f) (hp : p ∈ Set.Icc (0:ℝ) 1) (x : Labels n L)
    (F : Bits n → ℝ) :
    (((test (h.thin hp)).column n).kernel x).expect F =
      (coins p n).expect (fun z => (draw α f z x).expect F) := by
  unfold coins draw
  rw [expect_iterated (fun _ : Fin n => coin p) (fun i => branches (α*f (x i)))]
  simp only [single_mix hp (h _)]
  simp only [Side.column,Side.tensor,Side.atLabel,test,mul_assoc]

theorem expected_slots (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    (coins p n).expect (fun z => ((slots z).card:ℝ)) = n*p := by
  have he (z : Bits n) : ((slots z).card:ℝ) = ∑ i, if z i then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [slots]
  have hc (i : Fin n) :
      (coins p n).expect (fun z => if z i then (1:ℝ) else 0) = p := by
    rw [coins,coordinate (fun _ => coin p) i (fun y : Bool => if y then (1:ℝ) else 0),coin_mean hp]
    simp
  simp only [he,expect_sum,hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end NoisyBit
end Visibility
