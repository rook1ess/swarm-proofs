module

public import Astra.GridPower

@[expose] public section
noncomputable section
namespace Astra.Grid

variable (m : ℕ) [NeZero m] {a : ℤ} {u η : ℝ}

omit [NeZero m] in
theorem depth_lip (x y : ℤ) :
    |depth m x-depth m y| ≤ |position m x-position m y| := by
  have h := abs_abs_sub_abs_le_abs_sub (position m x) (position m y)
  unfold depth
  rw [abs_le]
  have h₁ := (abs_le.mp h).1
  have h₂ := (abs_le.mp h).2
  have hh := abs_nonneg (position m x-position m y)
  constructor
  · rw [le_sub_iff_add_le,add_max]
    exact max_le (by linarith [le_max_left (0:ℝ) (1-|position m x|)])
      (by linarith [le_max_right (0:ℝ) (1-|position m x|)])
  rw [sub_le_iff_le_add,add_max]
  exact max_le (le_max_of_le_left (by linarith)) (le_max_of_le_right (by linarith))

theorem edge_depth (z : ℤ) (hu : |(a:ℝ)| ≤ u*m) :
    depth m (z-a) ∈ Set.Icc (0:ℝ) (depth m z+u) ∧
    depth m (z+a) ∈ Set.Icc (0:ℝ) (depth m z+u) ∧
    |depth m (z-a)-depth m (z+a)| ≤ u := by
  have hp := pos m
  have he : |position m a| ≤ u/2 := by
    rw [position,abs_div,abs_of_pos (by positivity : 0 < 2*(m:ℝ)),div_le_iff₀ (by positivity)]
    linarith
  have hx : position m (z-a)-position m z = -position m a := by
    simp only [position,Int.cast_sub]; ring
  have hy : position m (z+a)-position m z = position m a := by
    simp only [position,Int.cast_add]; ring
  have hz : position m (z-a)-position m (z+a) = -2*position m a := by linarith only [hx,hy]
  have h₁ := depth_lip m (z-a) z
  have h₂ := depth_lip m (z+a) z
  have h₃ := depth_lip m (z-a) (z+a)
  rw [hx,abs_neg] at h₁
  rw [hy] at h₂
  rw [hz,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₃
  refine ⟨⟨(depth_bound m _).1,?_⟩,⟨(depth_bound m _).1,?_⟩,by linarith⟩
  · linarith [(abs_le.mp h₁).2,abs_nonneg (position m a)]
  · linarith [(abs_le.mp h₂).2,abs_nonneg (position m a)]

theorem edge_weight₁ (z : ℤ) (hu : |(a:ℝ)| ≤ u*m) (hh : u ∈ Set.Icc (0:ℝ) 1) :
    |w m (z-a)-w m (z+a)| ≤ 1024*u*(depth m z^4+u^4) := by
  obtain ⟨hx,hy,h⟩ := edge_depth m z hu
  exact eighth_first (depth_bound m z) hh hx hy h

theorem edge_weight₂ (z : ℤ) (hu : |(a:ℝ)| ≤ u*m) (hh : 0 ≤ u)
    (hη : η ∈ Set.Ioc (0:ℝ) 1) :
    |w m (z-a)-w m (z+a)| ≤ 1024*(η*w m z+(u/η)^8) := by
  obtain ⟨hx,hy,h⟩ := edge_depth m z hu
  exact eighth_second (depth_bound m z).1 hh hη hx hy h

omit [NeZero m] in
theorem shift_size (hu : |(a:ℝ)| ≤ u*m) (hh : u ≤ 1) :
    |a| ≤ 2*(m:ℤ) := by
  have he := hu.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hh)
  have : |a| ≤ (m:ℤ) := by exact_mod_cast he
  omega

end Astra.Grid
