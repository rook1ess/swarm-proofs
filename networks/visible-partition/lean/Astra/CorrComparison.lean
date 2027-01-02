module

public import Astra.CorrMass

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw

variable {X Y : Type} [Fintype X] [Fintype Y] (N : Signal X Y) (p q : FiniteLaw X)

def linearPair (x v : X) := N.base.expect fun y => N.centered p y x*N.lr v y

theorem inner_variance :
    N.innerCov p q = p.expect (fun x => q.covariance (N.linearPair p x) (N.linearPair p x)) := by
  rw [inner_square]
  apply p.expect_congr
  intro x
  rw [secondCenter]
  apply q.expect_congr
  intro v
  have he : N.pairing p q x v = N.linearPair p x v-q.expect (N.linearPair p x) := by
    unfold linearPair
    rw [swap_expect q N.base,← expect_sub]
    apply N.base.expect_congr
    intro y
    rw [expect_mul_left,← mul_sub]; rfl
  rw [he]

variable {p q} {c h : ℝ}

theorem inner_dom (r : FiniteLaw X) (hp : p.Dom q c) :
    N.innerCov r p ≤ c*N.innerCov r q := by
  rw [inner_variance,inner_variance,← expect_mul_left]
  exact r.expect_mono fun _ => hp.var _

theorem corr_dom (hc : 0 ≤ c) (hp : p.Dom q c) : N.corr p ≤ c^2*N.corr q := by
  rw [corr,corr,sq,mul_assoc]
  apply (N.inner_dom p hp).trans
  rw [N.inner_comm p q]
  exact mul_le_mul_of_nonneg_left (N.inner_dom q hp) hc

variable (p)

theorem cov_revise (y z : Y) :
    N.cov p y z = N.mix p y*(N.mix (N.revise p y) z-N.mix p z) := by
  rw [mul_sub,← N.revise_mix]
  rfl

theorem corr_second (hh : ∀ x y, N.lr x y ≤ h) :
    N.corr p ≤ h*(p.after N.send N.secondCost - N.secondCost p) := by
  rw [← N.base_motion,corr_formula,output_expect]
  simp only [send_expect]
  rw [swap_expect p N.base,← expect_mul_left]
  apply N.base.expect_mono
  intro y
  rw [expect_mul_right]
  change _ ≤ h*(N.mix p y*_)
  rw [← mul_assoc,← expect_mul_left]
  apply N.base.expect_mono
  intro z
  rw [cov_revise,mul_pow]
  have hu : N.mix p y ≤ h := (p.expect_mono fun x => hh x y).trans_eq (p.expect_const h)
  exact mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_right hu (N.mix_pos _ _).le)
    (sq_nonneg _)

theorem corr_gain (hh : ∀ x y, N.lr x y ≤ h) (hh' : 0 ≤ h) :
    N.corr p ≤ 6*h^2*(p.after N.send N.cost - N.cost p) := by
  apply (N.corr_second p hh).trans
  exact (mul_le_mul_of_nonneg_left (N.second_gain p N.send hh) hh').trans_eq (by ring)

end Astra.Signal

namespace Astra.Sym
open FiniteLaw Direction
variable {L Y : Type} [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype Y]
    (S : Sym L) {n : ℕ} [NeZero n] (B : Signal (Labels n L) Y)

theorem posterior_corr : (S.model.iid n).after B.send (Direction.noisy S n).corr ≤
    6*S.upper^2*S.gainNoise B 1 := by
  rw [gainNoise,Signal.future,Signal.after_both]
  simp only [Signal.after_one]
  rw [← after_sub,← after_mul]
  exact after_mono _ _ fun r => (Direction.noisy S n).corr_gain r S.noisy_bound (one_pos.trans_le S.upper_ge).le

end Astra.Sym
