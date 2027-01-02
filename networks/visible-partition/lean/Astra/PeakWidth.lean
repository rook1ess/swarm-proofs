module

public import Astra.RatePeak

@[expose] public section
noncomputable section
namespace Astra.Comp.Side
open Grid Supply Binary Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
  {n m j : ℕ} [NeZero n] [NeZero m] {T R K t M C : ℝ}
variable {a : Side} {x : State S n}

def startCost (S : Sym L) (T : ℝ) :=
  108*(8*S.markBound+8*guardCost S T+1)+1

namespace Peak
variable (h : Peak a x m T R K j t)
include h

theorem root : 1 ≤ R := by linarith [h.scale.root]
theorem positive : 0 < R := zero_lt_one.trans_le h.root
theorem inverse : 1/(n:ℝ) ≤ 1/R := by
  rw [← h.scale.square]
  exact div_le_div_of_nonneg_left zero_le_one h.positive (le_self_pow₀ h.root (by decide))

theorem grid : j ≤ m :=
  (x.controlled h.scale h.time.1.le h.inside).1

theorem region : ∀ i ≤ 3*j+1, Fits (room T) t (x.supply.noise n i) :=
  (x.controlled h.scale h.time.1.le h.inside).2

theorem small : Small (t/n) S.upper := S.small h.time.1 (S.regular_down h.scale.regular h.time.2)

theorem tilt_range : x.tiltAt T t j ∈ Set.Icc (0:ℝ) (2*guardCost S T) :=
  Ramp.rate_range _ (guard_pos S h.scale.horizon).le h.inside

theorem touch (hC : 8*guardCost S T ≤ C) :
    Width.Touch m j (a.line x t) (a.flip.line x t) (x.priceAt T t) R K C := by
  constructor
  · intro i
    have hh := h.near x h.built i
    unfold score smoothLine at hh
    linarith only [hh]
  intro l hl
  rw [h.scale.square]
  apply (Ramp.bend (guard_pos S h.scale.horizon).le (scale_pos n) (x.base T t) j hl).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) (Nat.cast_nonneg _)

theorem velocity_bound :
    K*Width.slope R j/6 ≤
      2*(center (a.flip.gradient x h.small) m j-a.gradient x h.small (2*j))+
      3*Real.sqrt (scatter (a.flip.gradient x h.small) m j)+
      3*widthGap m (a.flip.gradient x h.small) j 4 + 1/(n:ℝ) +
      2*x.tiltAt T t j+4*guardCost S T/n := by
  have hh := (h.touch le_rfl).contact (j+1)
  have hs := spline_speed m j (a.shape x h.small h.time.1.le)
    (a.flip.shape x h.small h.time.1.le)
    (p := fun i => x.priceAt T t i + Width.toll R K i) hh
  rw [h.scale.square] at hs
  have he : x.priceAt T t (j+1)-x.priceAt T t j ≤ 2*x.tiltAt T t j+4*guardCost S T/n :=
    Ramp.next (guard_pos S h.scale.horizon).le (scale_pos n) _ _
  linarith only [hs,he,Width.toll_step h.root h.scale.toll j]

theorem wide (hK : startCost S T ≤ K) : R ≤ j := by
  by_contra! hj
  have hi := mul_le_mul_of_nonneg_left (Width.early h.positive hj.le) h.scale.toll
  have he := a.flip.curve x h.small h.time.1.le
  have hh := (a.curve x h.small h.time.1.le).bounds (2*j)
  have hw := div_le_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (guard_pos S h.scale.horizon).le) (scale_one n)
  have hu : 1/(n:ℝ) ≤ 1 := unitRate_le n
  unfold startCost at hK
  linarith only [hi,h.velocity_bound,(he.center_range m j).2,hh.1,
    he.scatter_small m j,he.gap_small m j,hu,hw,h.tilt_range.2,hK]

theorem width_pos (hK : startCost S T ≤ K) : 1 ≤ j := by
  exact_mod_cast h.root.trans (h.wide hK)

theorem gap (hK : startCost S T ≤ K) :
    widthGap m (a.flip.gradient x h.small) j 4 ≤ gapCost S.markBound / R :=
  (a.flip.curve x h.small h.time.1.le).gap_rate h.scale.root (h.wide hK) h.grid

end Peak
end Astra.Comp.Side
