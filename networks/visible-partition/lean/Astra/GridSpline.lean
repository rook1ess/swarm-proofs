module

public import Astra.GridShape

@[expose] public section
noncomputable section
namespace Astra.Grid
open FiniteLaw

variable {v g : ℕ → ℝ} {B : ℝ} (m : ℕ) [NeZero m] (j : ℕ) {k : ℕ} {z : ℤ}

def spline (m : ℕ) [NeZero m] (v : ℕ → ℝ) (j : ℕ) := av m fun z => interp v (time m j z)
def velocity (m : ℕ) [NeZero m] (g : ℕ → ℝ) (j : ℕ) :=
  av m fun z => speed m z*g (index m j z)
def widthGap (m : ℕ) [NeZero m] (g : ℕ → ℝ) (j k : ℕ) :=
  av m fun z => span g k (index m j z)

theorem mean_speed_gap (g : ℕ → ℝ) : |velocity m g j-2*center g m j| ≤
    3*Real.sqrt (scatter g m j) := by
  let h z := g (index m j z)-center g m j
  have he : velocity m g j-2*center g m j = av m (fun z => speed m z*h z) := by
    have hs := speed_mean m
    simp only [h,av,velocity,mul_sub,expect_sub,expect_mul_right] at hs ⊢
    rw [hs]
  rw [he]
  have hh (z : Node m) : |speed m z.val*h z.val| ≤ 3* |h z.val| := by
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans (speed_bound m z.property).1)]
    exact mul_le_mul_of_nonneg_right (speed_bound m z.property).2 (abs_nonneg _)
  apply ((law m).abs_expect_dom hh).trans
  rw [expect_mul_left]
  exact mul_le_mul_of_nonneg_left ((law m).absolute_second (fun z => h z.val)) (by norm_num)

theorem spline_tangent (h : Shape v g B) :
    v (2*j) ≤ spline m v j := by
  have hs := speed_mean m
  unfold av at hs
  have hh := (law m).expect_mono fun z => h.support (2*j)
    ((Nat.cast_nonneg _).trans (time_bounds m j z.property).1)
  simp only [time,expect_add,expect_const,expect_mul_left,expect_mul_right,
    expect_sub,hs,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact le_trans (by apply le_of_eq;ring) hh

theorem spline_forward (h : Shape v g B) :
    spline m v (j+k)-spline m v j ≤ k*velocity m g j+3*k*widthGap m g j (3*k+1) := by
  unfold spline velocity widthGap av
  rw [← expect_sub,← expect_mul_left,← expect_mul_left,← expect_add]
  apply expect_mono
  intro z
  have hb := speed_bound m z.property
  have ht := time_bounds m j z.property
  have hx : time m (j+k) z.val = time m j z.val + k*speed m z.val := by
    rw [time,time,Nat.cast_add,add_mul]
  have hi : index m (j+k) z.val + 1 ≤ index m j z.val + (3*k+1) := by
    apply Nat.succ_le_succ
    unfold index
    rw [hx]
    have he := Nat.floor_mono (add_le_add_right (mul_le_mul_of_nonneg_left hb.2
      (Nat.cast_nonneg (α := ℝ) k)) (time m j z.val))
    rw [show (k:ℝ)*3 = ((3*k:ℕ):ℝ) by push_cast;ring,
      Nat.floor_add_natCast ((Nat.cast_nonneg _).trans ht.1)] at he
    exact he
  apply (h.tilt ((Nat.cast_nonneg _).trans ht.1) _).trans
  rw [hx,add_sub_cancel_left]
  let i := index m j z.val
  let l := 3*k+1
  have ha := (h.high _).trans (h.mono hi)
  have hd : diffSeq v ⌊time m j z.val + k*speed m z.val⌋₊ ≤ g i + span g l i := by
    rw [← hx]
    exact ha.trans (by unfold span; linarith only [h.mono (Nat.sub_le i l)])
  have hp := zero_le_one.trans hb.1
  apply (mul_le_mul_of_nonneg_left hd (by positivity)).trans
  have he := mul_le_mul_of_nonneg_right hb.2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
      (h.toCurve.span_pos l i))
  change _ ≤ k*(speed m z.val*g i)+3*k*span g l i
  linarith only [he]

end Astra.Grid
