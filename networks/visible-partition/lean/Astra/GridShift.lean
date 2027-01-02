module

public import Astra.Grid

@[expose] public section
noncomputable section
namespace Astra.Grid
open FiniteLaw
variable (m : ℕ) [NeZero m] (f : ℤ → ℝ)
def av (f : ℤ → ℝ) := (law m).expect (fun z => f z.val)

theorem sum_av : Z m*av m f = ∑ z ∈ box m, w m z*f z := by
  unfold av expect
  rw [Finset.mul_sum]
  have hh (z : Node m) : Z m*((law m).weight z*f z.val) = w m z.val*f z.val := by
    change Z m*(w m z.val/Z m*f z.val) = _
    rw [← mul_assoc,mul_div_cancel₀ _ (Z_pos m).ne']
  simp_rw [hh]
  exact Finset.sum_attach (box m) (fun z => w m z*f z)

theorem neg_av : av m (fun z => f (-z)) = av m f := by
  apply mul_left_cancel₀ (Z_pos m).ne'
  rw [sum_av,sum_av]
  have hb (z : ℤ) (hz : z ∈ box m) : -z ∈ box m := by
    rw [box,Finset.mem_Icc] at hz ⊢
    omega
  refine Finset.sum_bij' (fun z _ => -z) (fun z _ => -z) hb hb
    (fun z _ => neg_neg z) (fun z _ => neg_neg z) (fun z _ => ?_)
  simp [w,depth,position,neg_div]

theorem speed_mean : av m (speed m) = 2 := by
  have he (z : ℤ) : speed m (-z) = 4-speed m z := by
    simp only [speed,position,Int.cast_neg]
    ring
  have ht := neg_av m (speed m)
  simp only [he,av,expect_sub,expect_const] at ht
  unfold av
  linarith only [ht]

omit [NeZero m] in
theorem shift_box {a z : ℤ} (ha : |a| ≤ 2*(m:ℤ)) (hz : z ∈ box m) :
    z+a ∈ extended m := by
  rw [abs_le] at ha
  rw [box,Finset.mem_Icc] at hz
  rw [extended,Finset.mem_Icc]
  omega

theorem shift_sum {a : ℤ} (ha : |a| ≤ 2*(m:ℤ)) :
    Z m * av m (fun z => f (z+a)) = ∑ z ∈ extended m, w m (z-a)*f z := by
  rw [sum_av]
  let T := (box m).image (fun z => z+a)
  have hs : T ⊆ extended m := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact shift_box m ha hu
  rw [← Finset.sum_subset hs]
  · rw [Finset.sum_image (by intro x _ y _ h;exact add_right_cancel h)]
    simp only [add_sub_cancel_right]
  intro i _ hi
  have ho : i-a ∉ box m := fun hz => hi (Finset.mem_image.mpr ⟨_,hz,sub_add_cancel i a⟩)
  rw [outside m ho,zero_mul]

theorem extended_sum : Z m*av m f = ∑ z ∈ extended m, w m z*f z := by
  simpa using shift_sum m f (a := 0) (by simp)

theorem extended_card : ((extended m).card:ℝ) ≤ 2304*Z m := by
  have he : (extended m).card = 8*m+1 := by
    rw [extended,Int.card_Icc];omega
  rw [he]
  push_cast
  linarith [one m,sum_low m]

theorem shift_difference {a : ℤ} (ha : |a| ≤ 2*(m:ℤ)) :
    Z m*av m (fun z => f (z+a)-f (z-a)) =
      ∑ z ∈ extended m, (w m (z-a)-w m (z+a))*f z := by
  have hn : |-a| ≤ 2*(m:ℤ) := by rwa [abs_neg]
  rw [av,expect_sub,mul_sub]
  change Z m*av m (fun z => f (z+a))-Z m*av m (fun z => f (z-a)) = _
  rw [shift_sum m f ha]
  simp only [sub_eq_add_neg]
  rw [shift_sum m f hn]
  simp only [sub_eq_add_neg,neg_neg,add_mul,neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]

end Astra.Grid
