module
public import Visibility.InputRatio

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

def Edits (A : Side (Labels n L) Y) (C : ℝ) : Prop :=
  ∀ (x : Labels n L) (a : L),
    (∀ i, cross A x (update x i a) (update x i a) ≤ C) ∧
    ∀ i j, i ≠ j → cross A x (update x i a) (update x j a) = 1

def MomentBound (H : Side L Y) (C : ℝ) := ∀ s a, cross H s a a ≤ C

variable {A : Side (Labels n L) Y} {R : Side (Labels n L) Z} (H : Side L Y)

omit [Fintype L] in
theorem Edits.append (h : Edits A C) (g : Edits R D) : Edits (A.append R) (C*D) := by
  intro x a
  constructor
  · intro i
    rw [append_cross]
    exact mul_le_mul ((h x a).1 i) ((g x a).1 i) (cross_nonneg _ _ _)
      ((cross_nonneg _ _ _).trans ((h x a).1 i))
  · intro i j he
    rw [append_cross,(h x a).2 i j he,(g x a).2 i j he,mul_one]

omit [Fintype X] in
theorem copies_cross (x a b : X) (k : ℕ) :
    cross (copies W k) x a b = cross W x a b ^ k := by
  rw [copies,cross_tensor];simp

omit [Fintype L] in
theorem Edits.copies (h : Edits A C) (k : ℕ) : Edits (copies A k) (C^k) := by
  intro x a
  constructor
  · intro i
    rw [copies_cross]
    exact pow_le_pow_left₀ (cross_nonneg _ _ _) ((h x a).1 i) _
  · intro i j he
    rw [copies_cross,(h x a).2 i j he,one_pow]

omit [Fintype L] in
theorem site_cross [NeZero n] (x a b : Labels n L) :
    cross (site H n) x a b = (uniform (Fin n)).expect fun i => cross H (x i) (a i) (b i) := by
  have he (u : Labels n L) (i : Fin n) (y : Y) :
      shift (site H n) x u (i,y) = shift H (x i) (u i) y :=
    mul_div_mul_left _ _ (uniform_full i).ne'
  unfold cross
  change ((uniform (Fin n)).bind fun i => H.kernel (x i)).expect _ = _
  rw [expect_bind]
  exact expect_congr _ fun i => expect_congr _ fun y => by rw [he,he]

omit [Fintype L] in
theorem site_edits [NeZero n] (h : MomentBound H C) : Edits (site H n) (1+C/n) := by
  intro x a
  constructor
  · intro i
    rw [site_cross]
    have he (j : Fin n) : cross H (x j) (update x i a j) (update x i a j) ≤
        1 + if j=i then C else 0 := by
      split
      · exact (h _ _).trans (le_add_of_nonneg_left zero_le_one)
      · rename_i h'
        rw [update_of_ne h',add_zero,(cross_one H _ _).1]
    apply (expect_mono _ he).trans_eq
    rw [expect_add,expect_const,expect_uniform,Fintype.card_fin];simp
  · intro i j he
    rw [site_cross]
    apply Eq.trans _ ((uniform (Fin n)).expect_const 1)
    apply expect_congr
    intro u
    by_cases hu : u=i
    · rw [update_of_ne (by exact fun e => he (hu.symm.trans e) : u ≠ j)]
      exact (cross_one H _ _).2
    rw [update_of_ne hu]
    exact (cross_one H _ _).1

end MarkFlow
end Visibility
