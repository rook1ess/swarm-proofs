module

public import Astra.Tests

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary

variable {L : Type*} [Fintype L] {n : ℕ} [NeZero n] [DecidableEq L]

def pin (p : FiniteLaw (Labels n L)) (F : FiniteLaw (Labels n L) → ℝ) :=
  (uniform (Fin n)).expect fun j => p.after (deterministic (fun x => x j)) F

namespace Model
variable (M : Model L) (p : FiniteLaw (Labels n L)) {l h : ℝ}

def proxy (i j : Fin n) := p.expect fun z => p.expect fun x => M.kernel (x i) (z j)
def productEnergy := (uniform (Fin n)).expect
  (fun i => (uniform (Fin n)).expect (fun j => Λ (M.proxy p i j))) / 2

def tests (i : Fin n) := ∑ a : L, p.expect (fun x => M.kernel (x i) a)^2
def monitor := (uniform (Fin n)).expect (M.tests p)

omit [NeZero n] [DecidableEq L] in
theorem tests_cap (hb : M.Limits l h) (i : Fin n) :
    M.tests p i ∈ Set.Icc 0 (qreal L*h^2) := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  have hp (a : L) : p.expect (fun x => M.kernel (x i) a)^2 ≤ h^2 := by
    have hu := p.expect_interval (fun x => hb (x i) a)
    exact pow_le_pow_left₀ (p.expect_nonneg fun x => (M.positive (x i) a).le) hu.2 2
  simpa only [tests,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,qreal] using
    Finset.sum_le_sum (s := Finset.univ) (fun a _ => hp a)

omit [DecidableEq L] in
theorem monitor_cap (hb : M.Limits l h) :
    M.monitor p ∈ Set.Icc 0 (qreal L*h^2) :=
  expect_interval _ (M.tests_cap p hb)

omit [NeZero n] in
theorem pair_pin (hl : 0 < l) (hh : 1 ≤ h) (hb : M.Limits l h) (i j : Fin n) :
    (M.pairScore p i j - Λ (M.proxy p i j))^2 ≤
      (2/l + 2*h)^2 *
      (p.after (deterministic (fun x => x j)) (fun r => M.tests r i) - M.tests p i) := by
  have hpx := p.expect_interval (fun x => hb (x i) (x j))
  have hpy := p.expect_interval (fun z => p.expect_interval (fun x => hb (x i) (z j)))
  have he := Λ_lip (hl.trans_le hpx.1) (hl.trans_le hpy.1)
    (log_cap hl hh ⟨by linarith [hpx.1],by linarith [hpx.2]⟩)
    (log_cap hl hh ⟨by linarith [hpy.1],by linarith [hpy.2]⟩)
  have hs := sq_le_sq.mpr (he.trans (le_abs_self _))
  rw [mul_pow,sq_abs] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (p.pin_test (fun x => x j) (fun x a => M.kernel (x i) a)) (sq_nonneg _))

theorem pin_error (hl : 0 < l) (hh : 1 ≤ h) (hb : M.Limits l h) :
    (M.jointEnergy p - M.productEnergy p)^2 ≤
      ((2/l + 2*h)^2 / 4) * (pin p M.monitor - M.monitor p) := by
  let u := uniform (Fin n)
  let f := fun i j => M.pairScore p i j - Λ (M.proxy p i j)
  have hs : M.jointEnergy p - M.productEnergy p = u.expect (fun j =>
      u.expect (fun i => f i j))/2 := by
    rw [jointEnergy,productEnergy,← sub_div,← expect_sub]
    simpa only [f,expect_sub,u] using congrArg (fun y : ℝ => y/2) (u.swap_expect u f)
  rw [hs,div_pow,show (2:ℝ)^2 = 4 by norm_num,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((u.sq_expect_le_expect_sq _).trans ?_) (by norm_num)
  rw [pin,monitor,← u.expect_const (u.expect (M.tests p))]
  rw [← expect_sub,← expect_mul_left]
  apply expect_mono
  intro j
  apply (u.sq_expect_le_expect_sq _).trans
  unfold after monitor
  rw [swap_expect _ _ (fun y i => M.tests _ i),← expect_sub,← expect_mul_left]
  exact u.expect_mono fun i => M.pair_pin p hl hh hb i j

end Model
end Astra
