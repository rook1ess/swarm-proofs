module

public import Astra.PeakWidth

@[expose] public section
noncomputable section
namespace Astra.Comp.Side
open Grid Supply Binary Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
  {n m j : ℕ} [NeZero n] [NeZero m] {T R K t M C : ℝ}
variable {a : Side} {x : State S n}

namespace Peak
variable (h : Peak a x m T R K j t)

def μ := a.point x h.small (2*j)
def ν := a.flip.mix x h.small m j
def J := a.flip.loss x h.small m j
def err := a.expense x h.small (2*j)
def avgErr := a.flip.outlay x h.small m j
def total := 1/R+h.err+h.avgErr
def slack (_h : Peak a x m T R K j t) :=
  x.tiltAt T t j + guardCost S T/n + 1/(n:ℝ) + gapCost S.markBound/R
def Q := S.Hamiltonian h.ν - S.Hamiltonian h.μ + h.slack

include h
theorem mean₁ : Centered h.μ := a.point_mean x h.small _
theorem mean₂ : Centered h.ν := a.flip.mix_mean x h.small _ _
theorem err_range : h.err ∈ Set.Icc 0 S.riskCap := a.expense_bounds x h.small _
theorem avg_range : h.avgErr ∈ Set.Icc 0 (2*S.riskCap) := a.flip.outlay_range x h.small m j
theorem loss_pos : 0 ≤ h.J := a.flip.loss_nonneg x h.small m j h.time.1.le

theorem marks (hK : startCost S T ≤ K) {Y : Type} [Fintype Y] (D : Direction L Y) :
    S.coupling h.μ D.law-S.coupling h.ν D.law ≤ h.slack := by
  have hh := h.near _ (h.built.step D) j
  rw [score,score,h.scale.square] at hh
  have hm : (x.add D).priceAt T t j - x.priceAt T t j ≤ x.tiltAt T t j+guardCost S T/n := by
    have hi : (x.add D).base T t = x.base T t+1/n := by
      rw [State.base,State.add_mass,State.base,unitRate]; ring
    unfold State.priceAt
    rw [hi]
    exact Ramp.mark (guard_pos S h.scale.horizon).le (scale_pos n) _ _
  unfold μ ν slack
  linarith only [hh,hm,(a.point_mark x h.small h.time.1.le (2*j) D).1,
    a.flip.smooth_mark_step x h.small m j h.time.1.le D,h.gap hK]

theorem gap_pos (hK : startCost S T ≤ K) : 0 ≤ h.Q := by
  unfold Q
  linarith only [S.energy_comparison h.mean₁ h.mean₂ (h.marks hK)]

theorem retreat :
    ∀ᶠ u in 𝓝[<] t, n*(t-u)*(2*x.tiltAt T t j-1/R) ≤
      x.priceAt T t j-x.priceAt T u j := by
  have hd := guard_pos S h.scale.horizon
  have hp := h.positive
  have he := sub_lt_self t (show 0 < (1/R)/(4*guardCost S T+1) by positivity)
  filter_upwards [(lt_mem_nhds he).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with u hu hv
  have hh := Ramp.retreat hd.le (x.reach T t j) (le_of_lt hv) hu.le
  rw [show x.reach T t j-2*(t-u) = x.reach T u j by rw [x.reach_eq,x.reach_eq]; ring] at hh
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans_eq (mul_sub _ _ _)

theorem time_bound (hK : startCost S T ≤ K) (hc : S.MarkedEstimate (room T) C)
    (hC : 0 ≤ C) :
    K/R + h.J + (S.Hamiltonian h.ν-S.Hamiltonian h.μ) + 2*x.tiltAt T t j ≤
      C*h.err+C*h.avgErr+3*(1/R)+gapCost S.markBound/R := by
  have hp := one_div_pos.mpr h.positive
  have ha := a.point_upper x h.small h.built h.scale.large hc h.time.1 hp (2*j) (h.region _ (by omega))
  have hb := a.flip.smooth_lower x h.small m j h.built h.scale.large hc hC h.time.1 hp
    (h.width_pos hK) h.region
  have hleft : ∀ᶠ u in 𝓝[<] t, u ∈ Set.Ico 0 t := by
    filter_upwards [(lt_mem_nhds h.time.1).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with u hu hl
    exact ⟨hu.le,hl⟩
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := (hleft.and (ha.and (hb.and h.retreat))).exists
  have ht := h.top u ⟨hu.1,hu.2.le.trans h.time.2⟩
  have hd := mul_pos (scale_pos n) (sub_pos.mpr hu.2)
  rw [score,score] at ht
  unfold height at h₁
  unfold μ ν err avgErr J
  apply le_of_mul_le_mul_left _ hd
  linarith only [h₁,h₂,h₃,ht,mul_le_mul_of_nonneg_left (h.gap hK) hd.le]

end Peak
end Astra.Comp.Side
