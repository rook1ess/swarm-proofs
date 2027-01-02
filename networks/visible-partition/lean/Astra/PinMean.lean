module

public import Astra.Pin

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary

variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} [NeZero n]
  (p : FiniteLaw (Labels n L))

/-- Independent uniform reveals. In smoothPins the count is sampled
    uniformly from 0 through k-1. Drawing a site twice is allowed. -/
def pins (k : ℕ) (F : FiniteLaw (Labels n L) → ℝ) (p : FiniteLaw (Labels n L)) :=
  (fun f r => pin r f)^[k] F p

def smoothPins (k : ℕ) [NeZero k] (F : FiniteLaw (Labels n L) → ℝ)
    (p : FiniteLaw (Labels n L)) :=
  (uniform (Fin k)).expect fun j => pins j.val F p

theorem pins_step (k : ℕ) (F : FiniteLaw (Labels n L) → ℝ) :
    pins (k+1) F p = pin p (pins k F) := congrFun (Function.iterate_succ_apply' (fun f r => pin r f) k F) p

theorem pins_const (k : ℕ) (c : ℝ) : pins k (fun _ => c) p = c := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [pins_step,pin,after,ih,expect_const]

theorem pins_interval (k : ℕ) {F : FiniteLaw (Labels n L) → ℝ} {l h : ℝ}
    (hF : ∀ x, F x ∈ Set.Icc l h) : pins k F p ∈ Set.Icc l h := by
  induction k generalizing p with
  | zero => exact hF p
  | succ k ih =>
    rw [pins_step]
    exact expect_interval _ fun _ => p.after_interval _ ih

variable {F G H : FiniteLaw (Labels n L) → ℝ} {a b : ℝ}

theorem pins_bound (k : ℕ) (h : ∀ p, (F p - G p)^2 ≤ a * (pin p H - H p) + b) :
    (pins k F p - pins k G p)^2 ≤ a * (pins (k+1) H p - pins k H p) + b := by
  induction k generalizing p with
  | zero => exact h p
  | succ k ih =>
    rw [pins_step _ k F, pins_step _ k G,pins_step _ (k+1) H,pins_step _ k H]
    unfold pin after
    rw [← expect_sub,← expect_sub,← expect_mul_left,
      ← (uniform (Fin n)).expect_const b,← expect_add]
    refine (sq_expect_le_expect_sq _ _).trans (expect_mono _ ?_)
    intro j
    let y := p.output (deterministic (fun x => x j))
    rw [← expect_sub,← expect_sub,← expect_mul_left,← y.expect_const b,← expect_add]
    exact (y.sq_expect_le_expect_sq _).trans (y.expect_mono fun _ => ih _)

theorem smooth_error (k : ℕ) [NeZero k] (ha : 0 ≤ a) {C : ℝ}
    (hc : ∀ p, H p ∈ Set.Icc 0 C)
    (h : ∀ p, (F p - G p)^2 ≤ a * (pin p H - H p) + b) :
    (smoothPins k F p - smoothPins k G p)^2 ≤ a * C/k + b := by
  have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  unfold smoothPins
  rw [← expect_sub]
  refine (sq_expect_le_expect_sq _ _).trans ((expect_mono _
    (fun j : Fin k => pins_bound p j.val h)).trans ?_)
  rw [expect_add,expect_mul_left,expect_const,expect_uniform,Fintype.card_fin,
    ← Finset.sum_range (f := fun i => pins (i+1) H p - pins i H p)]
  rw [Finset.sum_range_sub (fun i => pins i H p),← mul_div_assoc]
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((sub_le_self _ (hc p).1).trans
      (pins_interval p k hc).2) ha) hk.le) _

namespace Model

variable (M : Model L) {t l h : ℝ}

/-- Averaging over a short pinning interval decouples the two endpoints
    in the *actual* simple graph derivative, including diagonal terms. -/
theorem slope_pinned (s : Small (t/n) h) (hl : 0 < l) (hb : M.Limits l h) :
    (M.graphSlope p t - M.observe p t M.productEnergy)^2 ≤
      ((2/l + 2*h)^2 / 2) *
        (M.observe p t (fun r => pin r M.monitor) - M.observe p t M.monitor)
        + 2*((t*fee l h + 2*h^2)/n)^2 := by
  have he := sq_le_sq.mpr ((M.slope_error p s hl hb).trans (le_abs_self _))
  have hi : (M.observe p t M.jointEnergy - M.observe p t M.productEnergy)^2 ≤
      ((2/l+2*h)^2 / 4) * (M.observe p t (fun r => pin r M.monitor) - M.observe p t M.monitor) := by
    unfold observe
    rw [← expect_sub,← expect_sub,← expect_mul_left]
    exact (sq_expect_le_expect_sq _ _).trans (expect_mono _ fun _ => M.pin_error _ hl s.top hb)
  nlinarith only [he,hi,sq_nonneg ((M.graphSlope p t - M.observe p t M.jointEnergy) -
    (M.observe p t M.jointEnergy - M.observe p t M.productEnergy))]

end Model
end Astra
