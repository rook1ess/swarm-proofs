module
public import Visibility.CoarseExperiment
public import Visibility.PairExponential

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open SmallCoupling
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {n : ℕ}

def refinements (c : Labels n C) (i : Fin n) :=
  (M.within π (c i)).bind fun _ => M.within π (c i)

def variation (c d : C) (a b : L) :=
  M.kernel (insideClass π c a) (insideClass π d b) - (M.quotient π).kernel c d

theorem variation_symm (c d : C) (a b : L) :
    M.variation π c d a b = M.variation π d c b a := by
  rw [variation,variation,M.symmetric,(M.quotient π).symmetric]

theorem variation_zero (he : M.Equitable π) (c d : C) (a : L) :
    (M.within π d).expect (M.variation π c d a) = 0 := by
  unfold variation
  rw [expect_sub,expect_const,M.row_centered π he,sub_self]

def pairedInteraction (t : ℝ) (c : Labels n C) : Pair (Fin n) (L × L) :=
  fun i j x y =>
    if i = j then 0 else
      let b := (M.quotient π).kernel (c i) (c j)
      t/(2*b*(n-t*b)) *
        (M.variation π (c i) (c j) x.1 y.1 * M.variation π (c i) (c j) x.2 y.2)

theorem centered_interaction (he : M.Equitable π) (t : ℝ) (c : Labels n C) :
    Centered (M.refinements π c) (M.pairedInteraction π t c) := by
  constructor
  · intro i j x y
    by_cases h : i = j
    · subst j; simp [pairedInteraction]
    simp only [pairedInteraction,ite_eq_right h,ite_eq_right (Ne.symm h),
      M.variation_symm π (c i) (c j),(M.quotient π).symmetric (c i) (c j)]
  · intro i x y
    simp [pairedInteraction]
  · intro i j x
    unfold pairedInteraction
    by_cases h : i = j
    · simp [h]
    simp only [ite_eq_right h,refinements,expect_bind,expect_mul_left,
      variation_zero _ _ he,mul_zero,expect_const]

/-- A sufficient numerical condition for the short initial density interval.
It concerns only the difference between a row and its class interaction. -/
def WeakResidual (t : ℝ) :=
  ∀ a b, 16*t*(M.kernel a b - (M.quotient π).kernel (π.val a) (π.val b))^2 ≤
    (M.quotient π).kernel (π.val a) (π.val b)

theorem variation_small {t : ℝ} (h : M.WeakResidual π t) (c d : C) (a b : L) :
    16*t*(M.variation π c d a b)^2 ≤ (M.quotient π).kernel c d := by
  simpa only [inside_class,variation] using h (insideClass π c a) (insideClass π d b)

theorem interaction_small {t : ℝ} (ht : 0 < t) (h : M.WeakResidual π t)
    (c : Labels n C) (hn : 0 < (n:ℝ)) (hu : ∀ i j, 2*t*(M.quotient π).kernel i j ≤ n)
    (i j : Fin n) (x y : L × L) :
    |M.pairedInteraction π t c i j x y| ≤ (1/(8*(n:ℝ)))/2 := by
  by_cases hij : i = j
  · rw [pairedInteraction,ite_eq_left hij,abs_zero]; positivity
  let b := (M.quotient π).kernel (c i) (c j)
  have hb : 0 < b := (M.quotient π).positive _ _
  have he : 2*t*b ≤ n := hu _ _
  have hd : 0 < (n:ℝ)-t*b := by linarith
  let v := M.variation π (c i) (c j)
  have hv (a l : L) : 16*t*(v a l)^2 ≤ b := M.variation_small π h _ _ a l
  have hm : 16*t * |v x.1 y.1 * v x.2 y.2| ≤ b := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left (sq_nonneg (|v x.1 y.1|-|v x.2 y.2|)) ht.le
    rw [sub_sq,sq_abs,sq_abs] at hh
    linarith only [hh,hv x.1 y.1,hv x.2 y.2]
  rw [pairedInteraction,ite_eq_right hij,abs_mul]
  change |t/(2*b*(n-t*b))| * |v x.1 y.1 * v x.2 y.2| ≤ _
  rw [abs_of_pos (by positivity : 0 < t/(2*b*(n-t*b)))]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hm hn.le,mul_le_mul_of_nonneg_left he hb.le]

end SBM
end Visibility
