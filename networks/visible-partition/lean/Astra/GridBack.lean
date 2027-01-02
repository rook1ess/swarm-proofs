module

public import Astra.GridSpline

@[expose] public section
noncomputable section
namespace Astra.Grid
open FiniteLaw

variable {v g u f : ℕ → ℝ} {B : ℝ} (m : ℕ) [NeZero m] (j : ℕ) {k : ℕ}

theorem spline_backward (h : Shape v g B) (hk : k ≤ j) :
    spline m v (j-k)-spline m v j ≤ -(k:ℝ)*velocity m g j+3*k*widthGap m g j (3*k+1) := by
  unfold spline velocity widthGap av
  rw [← expect_sub,← expect_mul_left,← expect_mul_left,← expect_add]
  apply expect_mono
  intro z
  have hb := speed_bound m z.property
  have ht := time_bounds m j z.property
  have hx : time m (j-k) z.val = time m j z.val - k*speed m z.val := by
    rw [time,time,Nat.cast_sub hk,sub_mul]
  have hi : index m j z.val - (3*k+1) ≤ index m (j-k) z.val := by
    unfold index
    rw [hx]
    have he : time m j z.val - ((3*k+1:ℕ):ℝ) ≤ time m j z.val - k*speed m z.val := by
      push_cast
      linarith [mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg (α := ℝ) k)]
    have hh := Nat.floor_mono he
    rwa [Nat.floor_sub_natCast] at hh
  apply (h.tilt ((Nat.cast_nonneg _).trans ht.1) _).trans
  rw [hx,sub_sub_cancel_left]
  let i := index m j z.val
  let l := 3*k+1
  have ha := (h.mono hi).trans (h.low _)
  have hd : g i-span g l i ≤ diffSeq v ⌊time m j z.val-k*speed m z.val⌋₊ := by
    rw [← hx]
    refine le_trans ?_ ha
    change g i-span g l i ≤ g (i-l)
    unfold span
    linarith only [h.mono (Nat.le_add_right i l)]
  have hp := zero_le_one.trans hb.1
  apply (mul_le_mul_of_nonpos_left hd (by exact neg_nonpos.mpr (by positivity))).trans
  have he := mul_le_mul_of_nonneg_right hb.2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
      (h.toCurve.span_pos l i))
  change _ ≤ -(k:ℝ)*(speed m z.val*g i)+3*k*span g l i
  linarith only [he]

theorem spline_bend (h : Shape v g B) (hk : k ≤ j) :
    spline m v (j+k)-spline m v j + (spline m v (j-k)-spline m v j) ≤
      6*k*widthGap m g j (3*k+1) := by
  linarith only [spline_forward m j (k := k) h,spline_backward m j h hk]

theorem spline_contact (hu : Shape u f B) (hv : Shape v g B) {e : ℝ} {p : ℕ → ℝ}
    (h : ∀ i, u (2*i)-spline m v i-p i ≤ u (2*j)-spline m v j-p j+e)
    (hk : k ≤ j) :
    k*span f k (2*j) ≤ 6*k*widthGap m g j (3*k+1) + (p (j+k)-p j+(p (j-k)-p j))+2*e := by
  have hi := hu.two_sided (j := 2*j) (k := k) (by omega)
  rw [show 2*j+k+k=2*(j+k) by omega,show 2*j-k-k=2*(j-k) by omega] at hi
  linarith only [hi,spline_bend m j hv hk,h (j+k),h (j-k)]

theorem spline_speed (hu : Shape u f B) (hv : Shape v g B) {e : ℝ} {p : ℕ → ℝ}
    (h : u (2*(j+1))-spline m v (j+1)-p (j+1) ≤ u (2*j)-spline m v j-p j+e) :
    p j-p (j+1) ≤ 2*(center g m j-f (2*j)) + 3*Real.sqrt (scatter g m j)+
      3*widthGap m g j 4+e := by
  have hi := (hu.rise (2*j) (2*(j+1)) (by omega)).1
  push_cast at hi
  have hh := spline_forward m j (k := 1) hv
  norm_num at hh
  linarith only [h,hi,hh,(abs_le.mp (mean_speed_gap m j g)).2]

end Astra.Grid
