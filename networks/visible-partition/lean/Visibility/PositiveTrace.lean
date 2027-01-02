module
public import Visibility.ProjectionMass

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Matrix DegreeTest
variable {L : Type*} [Fintype L] [DecidableEq L] {T : Matrix L L ℝ} {d : L → ℝ}

theorem preserve_left (h : ∀ j, ∑ i, d i * T i j = d j) (k : ℕ) :
    ∀ j, ∑ i, d i * (T^k) i j = d j := by
  have he : d ᵥ* T = d := funext h
  suffices d ᵥ* T^k = d from fun j => congrFun this j
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,← vecMul_vecMul,ih,he]

theorem power_nonneg (h : ∀ i j, 0 ≤ T i j) (k : ℕ) (i j : L) :
    0 ≤ (T^k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero,Matrix.one_apply];split <;> simp
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (ih _ _) (h _ _)

theorem stationary_trace (hd : ∀ i, 0 < d i) (ht : ∀ i j, 0 ≤ T i j)
    (h : ∀ j, ∑ i, d i*T i j = d j) (k : ℕ) :
    (T^k).trace ≤ Fintype.card L := by
  have he (j : L) : (T^k) j j ≤ 1 := by
    rw [← mul_le_mul_iff_right₀ (hd j),mul_one]
    exact (Finset.single_le_sum (f := fun i => d i*(T^k) i j)
      (fun i _ => mul_nonneg (hd i).le (power_nonneg ht k i j)) (Finset.mem_univ j)).trans_eq
      (preserve_left h k j)
  rw [Matrix.trace]
  exact (Finset.sum_le_sum fun j _ => he j).trans_eq (by simp)

variable {A : Type*} [Fintype A] {P : Mother A} {M : SBM L} {π : L → A} {w : ℕ → ℝ}

omit [DecidableEq L] in
theorem tilt_nonneg (M : SBM L) (hw : UnitWeight w) (i : L) : 0 ≤ tiltMass M w i :=
  mul_nonneg (M.full _).le (row_unit hw M i).1

theorem Extension.variance (h : Extension P M π) (hw : UnitWeight w)
    (h₂ : leading P (fun k => w k^2) = 1) : SmallVariance M w := by
  intro j
  apply stationary_trace (d := P.w ∘ π) (fun _ => P.pos _) (T := transition M (fun k => w k^2))
  · exact fun i k => mul_nonneg (tilt_nonneg M hw.square i) (M.positive _ _).le
  intro i
  exact (h.stationary (fun k => w k^2) i).trans (by rw [h₂,mul_one];rfl)

end Weighted
end Visibility
