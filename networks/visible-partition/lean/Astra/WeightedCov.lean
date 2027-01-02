module

public import Astra.CorrComparison

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw
variable {X Y : Type} [Fintype X] [Fintype Y] (N : Signal X Y) (p : FiniteLaw X)
    (a : Y → ℝ) {A h : ℝ}

def weightedPair (x u : X) :=
  N.base.expect fun y => a y*(N.centered p y x*N.centered p y u)

theorem centered_mean (y : Y) : p.expect (N.centered p y) = 0 := by
  unfold centered mix
  rw [expect_sub,expect_const,sub_self]

theorem weighted_mean (x : X) : p.expect (N.weightedPair p a x) = 0 := by
  unfold weightedPair
  rw [swap_expect]
  simp only [expect_mul_left,centered_mean,mul_zero,expect_const]

theorem weighted_sq :
    p.expect (fun x => p.expect (fun u => N.weightedPair p a x u^2)) =
    N.base.expect (fun y => N.base.expect (fun z => a y*a z*N.cov p y z^2)) := by
  have he x u : N.weightedPair p a x u^2 =
      N.base.expect fun y => N.base.expect fun z =>
        a y*a z*(N.centered p y x*N.centered p z x)*(N.centered p y u*N.centered p z u) := by
    rw [sq,weightedPair,← expect_mul_right]
    apply N.base.expect_congr
    intro y
    rw [← expect_mul_left]
    exact N.base.expect_congr fun _ => by ring
  simp only [he]
  simp_rw [swap_expect p N.base]
  simp only [expect_mul_right,expect_mul_left,centered_cov,sq]
  simp only [mul_assoc]

theorem weighted_le (ha : ∀ y, a y ∈ Set.Icc 0 A) :
    p.expect (fun x => p.expect (fun u => N.weightedPair p a x u^2)) ≤ A^2*N.corr p := by
  rw [weighted_sq,corr_formula,← expect_mul_left]
  apply N.base.expect_mono
  intro y
  rw [← expect_mul_left]
  apply N.base.expect_mono
  intro z
  rw [sq A]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (ha y).2 (ha z).2 (ha z).1 ((ha y).1.trans (ha y).2)) (sq_nonneg _)

theorem centered_bound (hh : ∀ x y, N.lr x y ≤ h) (x : X) (y : Y) :
    |N.centered p y x| ≤ h := by
  have he : N.mix p y ≤ h := (p.expect_mono fun u => hh u y).trans_eq (p.expect_const h)
  unfold centered
  exact abs_le.mpr ⟨by linarith [N.pos x y],by linarith [hh x y,N.mix_pos p y]⟩

theorem pairing_bound (hh : ∀ x y, N.lr x y ≤ h) (x u : X) :
    |N.pairing p p x u| ≤ h^2 := by
  apply abs_expect_le
  intro y
  rw [abs_mul,sq]
  exact mul_le_mul (N.centered_bound p hh _ _) (N.centered_bound p hh _ _) (abs_nonneg _)
    ((N.pos x y).le.trans (hh x y))

theorem weighted_bound (ha : ∀ y, a y ∈ Set.Icc 0 A) (hh : ∀ x y, N.lr x y ≤ h) (x u : X) :
    |N.weightedPair p a x u| ≤ A*h^2 := by
  apply abs_expect_le
  intro y
  rw [abs_mul,abs_mul,abs_of_nonneg (ha y).1,sq]
  exact mul_le_mul (ha y).2
    (mul_le_mul (N.centered_bound p hh _ _) (N.centered_bound p hh _ _) (abs_nonneg _)
      ((N.pos x y).le.trans (hh x y))) (by positivity) ((ha y).1.trans (ha y).2)

end Astra.Signal
