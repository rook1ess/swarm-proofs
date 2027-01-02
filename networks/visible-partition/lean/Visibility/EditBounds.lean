module
public import Visibility.GraphGram

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

variable {A : Side (Labels n L) Y} {R : Side (Labels n L) Z} (H : Side L Y)

omit [Fintype X] in
theorem iso_cross {U : Side X Y} {T : Side X Z} (h : U.Iso T) (x a b : X) :
    cross U x a b = cross T x a b := by
  apply Fintype.sum_equiv h.e
  intro y
  simp only [shift,h.channel]

omit [Fintype L] in
theorem GramBound.iso (e : A.Iso R) (h : GramBound R C) : GramBound A C := by
  intro x a u
  apply le_trans _ (h x a u)
  rw [weighted_var,weighted_var]
  simp only [iso_cross e,le_refl]

omit [Fintype L] in
theorem Edits.weaken (h : Edits A C) (e : C ≤ D) : Edits A D :=
  fun x a => ⟨fun i => ((h x a).1 i).trans e,(h x a).2⟩

omit [Fintype L] in
theorem column_edits (h : MomentBound H C) (n : ℕ) : Edits (H.column n) C := by
  intro x a
  have he (s u v : Labels n L) : cross (H.column n) s u v =
      ∏ i, cross H (s i) (u i) (v i) := cross_tensor (fun i : Fin n => H.atLabel i) _ _ _
  constructor
  · intro i
    rw [he,Finset.prod_eq_single i]
    · exact h _ _
    · intro j _ hj
      rw [update_of_ne hj]
      exact (cross_one H _ _).1
    · simp
  · intro i j hij
    rw [he]
    apply Finset.prod_eq_one
    intro u _
    by_cases hu : u=i
    · rw [update_of_ne (show u ≠ j from fun e => hij (hu.symm.trans e))]
      exact (cross_one H _ _).2
    rw [update_of_ne hu]
    exact (cross_one H _ _).1

omit [Fintype L] in
theorem bounded_moments (h : ∀ a y, |H.direct a y| ≤ B) : MomentBound H (exp (2*B)) := by
  intro s a
  have he (y) : shift H s a y ≤ exp (2*B) := by
    have hh := sub_le_sub (abs_le.mp (h a y)).2 (abs_le.mp (h s y)).1
    have ha := div_pos (H.positive a y) (H.positive s y)
    rw [shift,← log_le_iff_le_exp ha]
    unfold Side.direct at hh
    rw [← log_div (div_pos (H.positive _ _) (H.full _)).ne'
      (div_pos (H.positive _ _) (H.full _)).ne',div_div_div_cancel_right₀ (H.full y).ne'] at hh
    linarith only [hh]
  rw [cross,← transport H s a (shift H s a)]
  exact (expect_mono _ he).trans_eq (expect_const _ _)

omit [Fintype L] in
theorem batch_edits [NeZero n] (h : MomentBound H C) (hc : 0 ≤ C) (k : ℕ) :
    Edits (copies (site H n) k) (exp ((k:ℝ)*C/n)) := by
  apply ((site_edits H h).copies k).weaken
  rw [mul_div_assoc,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (C/n)]) k

end MarkFlow
end Visibility
