module

public import Astra.GridDrift

@[expose] public section
noncomputable section
namespace Astra.Grid
open FiniteLaw

variable {m : ℕ} [NeZero m] {f : ℤ → ℝ} {B X u η : ℝ} {a : ℤ}

theorem grid_cauchy (hx : 0 ≤ X) (hv : av m (fun z => f z^2) ≤ X^2) :
    ∑ z ∈ extended m, depth m z^4* |f z| ≤ 48*Z m*X := by
  have hz := Z_pos m
  apply le_of_sq_le_sq _ (by positivity)
  apply sq_sum_le_card_mul_sum_sq.trans
  have he z : (depth m z^4* |f z|)^2 = w m z*f z^2 := by
    rw [mul_pow,sq_abs,← pow_mul,w]
  simp_rw [he]
  rw [← extended_sum m (fun z => f z^2)]
  have hp : 0 ≤ av m (fun z => f z^2) := expect_nonneg _ fun _ => sq_nonneg _
  exact (mul_le_mul (extended_card m) (mul_le_mul_of_nonneg_left hv hz.le)
    (mul_nonneg hz.le hp) (by positivity)).trans_eq (by ring)

theorem grid_total (m : ℕ) [NeZero m] (hb : ∀ z, |f z| ≤ B) :
    ∑ z ∈ extended m, |f z| ≤ 2304*Z m*B := by
  apply (Finset.sum_le_sum (s := extended m) (fun z _ => hb z)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (extended_card m) ((abs_nonneg _).trans (hb 0))

theorem gap_mean (hx : 0 ≤ X) (hv : av m (fun z => f z^2) ≤ X^2) (hb : ∀ z, |f z| ≤ B)
    (hu : |(a:ℝ)| ≤ u*m) (hh : u ∈ Set.Icc (0:ℝ) 1) :
    av m (fun z => f (z+a)-f (z-a)) ≤ 1024*u*(48*X+2304*u^4*B) := by
  apply le_of_mul_le_mul_left _ (Z_pos m)
  rw [shift_difference m f (shift_size m hu hh.2)]
  have hc := hh.1
  apply le_trans (b := ∑ z ∈ extended m, 1024*u*(depth m z^4+u^4)* |f z|)
  · apply Finset.sum_le_sum
    intro z _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (edge_weight₁ m z hu hh) (abs_nonneg _)
  simp only [mul_assoc,← Finset.mul_sum,add_mul,Finset.sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (grid_cauchy hx hv)
      (mul_le_mul_of_nonneg_left (grid_total m hb) (pow_nonneg hc 4))) hc)
    (by norm_num : (0:ℝ) ≤ 1024)).trans_eq
  ring

theorem signed_square {x y : ℝ} (h : x ≤ y) :
    (y-x)^2 ≤ 2*(y* |y|-x* |x|) := by
  rcases le_total 0 x with he|he
  · rw [abs_of_nonneg he,abs_of_nonneg (he.trans h)]
    nlinarith
  rw [abs_of_nonpos he]
  rcases le_total 0 y with hh|hh
  · rw [abs_of_nonneg hh]; nlinarith [sq_nonneg (y+x)]
  rw [abs_of_nonpos hh]
  nlinarith

theorem gap_square (hv : av m (fun z => f z^2) ≤ X^2) (hb : ∀ z, |f z| ≤ B)
    (hf : ∀ z, f (z-a) ≤ f (z+a)) (hu : |(a:ℝ)| ≤ u*m) (hh : u ∈ Set.Icc (0:ℝ) 1)
    (hη : η ∈ Set.Ioc (0:ℝ) 1) :
    av m (fun z => (f (z+a)-f (z-a))^2) ≤ 2048*(η*X^2+2304*(u/η)^8*B^2) := by
  let g z := f z* |f z|
  have h₁ : av m (fun z => (f (z+a)-f (z-a))^2) ≤
      2*av m (fun z => g (z+a)-g (z-a)) := by
    rw [av,av,← expect_mul_left]
    exact expect_mono _ fun z => signed_square (hf z.val)
  have h₂ : ∀ z, |(f z)^2| ≤ B^2 := fun z => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp (hb z)).1 (abs_le.mp (hb z)).2
  apply h₁.trans
  apply le_of_mul_le_mul_left _ (Z_pos m)
  rw [mul_left_comm,shift_difference m g (shift_size m hu hh.2)]
  have ht := hη.1
  have hz := Z_pos m
  apply le_trans (b := 2*∑ z ∈ extended m, 1024*(η*w m z+(u/η)^8)*f z^2)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro z _
    apply (le_abs_self _).trans
    unfold g
    rw [abs_mul,abs_mul (f _),abs_abs,← sq,sq_abs]
    exact mul_le_mul_of_nonneg_right (edge_weight₂ m z hu hh.1 hη) (sq_nonneg _)
  have hs := grid_total m h₂
  simp only [abs_pow,sq_abs] at hs
  simp only [mul_assoc,← Finset.mul_sum,add_mul,Finset.sum_add_distrib]
  rw [← extended_sum m (fun z => f z^2)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hz.le) ht.le)
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (u/η)^8)))
    (by norm_num : (0:ℝ) ≤ 1024)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

end Astra.Grid
