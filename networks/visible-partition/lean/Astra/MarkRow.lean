module

public import Astra.RowProduct

@[expose] public section
noncomputable section
namespace Astra
open Function FiniteLaw Signal

theorem Signal.cross_diff {X Y : Type*} [Fintype Y] (K : Signal X Y) (x u v : X) :
    K.cross x u v-1 = K.base.expect fun y =>
      (K.lr u y-K.lr x y)*(K.lr v y-K.lr x y)/K.lr x y := by
  rw [← cross_center,send_expect]
  apply expect_congr
  intro y
  have h := K.pos x y
  unfold ratio
  field_simp

namespace Sym
variable {L : Type*} [Fintype L] (S : Sym L)

def rowCost := S.upper^2 / S.lower

theorem rowCost_pos [Nontrivial L] : 0 < S.rowCost :=
  div_pos (pow_pos (lt_of_lt_of_le one_pos S.upper_ge) _) S.lower_pos

theorem row_lower [Nonempty L] (a : L) (u : Msg L) : S.lower ≤ S.row a u := by
  unfold row lower
  nlinarith [mul_nonneg S.hr.1.le (mul_nonneg (qpos L).le (u.property.1 a))]

end Sym

namespace Direction
variable {L Y : Type*} [Fintype L] [Nontrivial L] [Fintype Y]
    (D : Direction L Y) (S : Sym L) {n : ℕ} [NeZero n]

theorem mark_limits (x : Labels n L) (z : Fin n × Y) :
    (D.mark S n).lr x z ∈ Set.Icc S.lower S.upper :=
  ⟨S.row_lower _ _,S.row_upper _ _⟩

theorem mark_row (n : ℕ) [NeZero n] : (D.mark S n).ExpRow (S.rowCost/n) := by
  intro x a i
  let K := D.mark S n
  let u j := update x j a
  have h0 (j : Fin n) (h : j ≠ i) : K.cross x (u i) (u j)-1 = 0 := by
    rw [cross_diff,← K.base.expect_const 0]
    apply expect_congr
    intro z
    by_cases hz : z.1 = i
    · simp [K,mark,u,hz,Ne.symm h]
    · simp [K,mark,u,hz]
  have hd : |K.cross x (u i) (u i)-1| ≤ S.rowCost/n := by
    rw [cross_diff]
    change |((uniform (Fin n)).bind (fun _ => D.base)).expect _| ≤ _
    rw [expect_bind,expect_uniform,Fintype.card_fin,Finset.sum_eq_single i]
    · rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      refine div_le_div_of_nonneg_right (abs_expect_le _ ?_) (Nat.cast_nonneg _)
      intro y
      have hu := D.mark_limits S (u i) (i,y)
      have hx := D.mark_limits S x (i,y)
      have h : |K.lr (u i) (i,y)-K.lr x (i,y)| ≤ S.upper :=
        abs_le.mpr ⟨by linarith [hu.1,hx.2,S.lower_pos],by linarith [hu.2,hx.1,S.lower_pos]⟩
      rw [abs_div,abs_mul,abs_of_pos (K.pos x _),← sq,sq_abs]
      exact (div_le_div_of_nonneg_right (sq_le_sq.mpr (h.trans (le_abs_self _)))
        (K.pos x _).le).trans (div_le_div_of_nonneg_left (sq_nonneg _) S.lower_pos hx.1)
    · intro j _ hj
      simp [K,mark,u,hj]
    · simp
  apply le_trans _ (Real.add_one_le_exp _)
  unfold rowNorm
  rw [Finset.sum_eq_single i,add_comm]
  · exact add_le_add hd le_rfl
  · intro j _ hj; rw [h0 j hj,abs_zero]
  · simp

end Direction
end Astra
