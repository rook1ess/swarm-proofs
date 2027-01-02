module
public import Visibility.SeriesTransfer

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open MeasureTheory Pin Visibility.Star Real Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
    {n m k : ℕ} [NeZero n] (M : SBM L) {t b C ε : ℝ}

def rootTest (t : ℝ) (f : C(Msg L,ℝ)) (Q : FiniteLaw (Labels n L)) :=
  (M.birth t Q).expect fun y => f (M.newRoot t Q y)

def rootTerm (t : ℝ) (f : C(Msg L,ℝ)) (k : ℕ) (Q : FiniteLaw (Labels n L)) :=
  (positions n k).expect fun z =>
    M.listMass t Q z * f (M.newRoot t Q (neighbors z)) - M.test t f (kids Q z)

def jointError (t : ℝ) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :=
  ∑ a, |M.listed t a Q z - M.star t a (kids Q z)|

theorem joint_mean (t : ℝ) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    (positions n k).expect (M.jointError t Q) = M.gapTotal t k Q := by
  unfold jointError gapTotal listGap
  rw [expect_fintype_sum]

variable (sm : Small (t/n) b) (hu : ∀ a d, M.kernel a d ≤ b)
include sm hu

omit [NeZero n] in
theorem new_joint (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :
    jointGap (M.listMass t Q z) (M.mass t (kids Q z))
      (M.newRoot t Q (neighbors z)) (M.root t (kids Q z)) = M.jointError t Q z := by
  simp only [jointGap,M.mass_type sm hu,M.root_weight,jointError]

theorem root_series (ht : 0 ≤ t) (f : C(Msg L,ℝ)) (Q : FiniteLaw (Labels n L)) :
    HasSum (fun k => pois t k * M.rootTerm t f k Q)
      (M.rootTest t f Q - M.bpValue t (emp Q) f) := by
  have h := (M.exact_birth sm hu Q fun y => f (M.newRoot t Q y)).sub
    (M.bpValue_sum ht (emp Q) f)
  unfold rootTest
  convert h using 1
  funext k
  rw [rootTerm,expect_sub,mul_sub,draw_sites Q k (M.test_cont t f.continuous)]

theorem root_estimate (ht : 0 ≤ t) (f : C(Msg L,ℝ)) (hc : 0 ≤ C) (hε : 0 ≤ ε)
    (hl : ∀ u v, |f u-f v| ≤ ε + C*distance₁ u v)
    (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    |M.rootTerm t f k Q| ≤ (‖f‖+2*C) * M.gapTotal t k Q + exp t * b^k * ε := by
  apply (abs_expect_sum (positions n k) _).trans
  rw [← joint_mean,← expect_mul_left,← (positions n k).expect_const (exp t*b^k*ε),← expect_add]
  apply expect_mono
  intro z
  apply (test_gap f hc hl (M.listMass t Q z) _ (M.mass_pos t (kids Q z)).le
    (M.newRoot t Q (neighbors z)) (M.root t (kids Q z))).trans
  rw [M.new_joint sm hu,mul_comm ε]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (M.mass_upper hu ht _) hε)

/-- Conditional, before drawing the incident edges. No centering of the
empirical law and no restriction on the old observation channel are assumed. -/
theorem birth_bp (hm : 0 < m) (K : Labels n L → FiniteLaw Y)
    (f : C(Msg L,ℝ)) (hc : 0 ≤ C) (hε : 0 ≤ ε)
    (hl : ∀ u v, |f u-f v| ≤ ε + C*distance₁ u v) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m
      (fun Q => |M.rootTest t f Q - M.bpValue t (emp Q) f|) ≤
      (‖f‖+2*C) * (exp (t*4*b)*cavityError t b (Fintype.card L) m n) + exp (t*b)*ε := by
  have ht : 0 < t := by
    simpa using (lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos
  have h := M.series_transfer sm hu (c := 1) zero_le_one
    (show 0 ≤ ‖f‖+2*C by positivity) hm K (F := M.rootTerm t f)
    (G := fun Q => M.rootTest t f Q - M.bpValue t (emp Q) f)
    (M.root_series sm hu ht.le f) (ε := ε)
    (by intro k Q; rw [one_pow,one_mul]; exact M.root_estimate sm hu ht.le f hc hε hl k Q)
  simpa only [mul_one] using h

end SBM
end Visibility
