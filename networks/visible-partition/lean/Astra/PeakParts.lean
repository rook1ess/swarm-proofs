module

public import Astra.PeakRead

@[expose] public section
noncomputable section
namespace Astra.Comp.Side
open Grid Supply Binary Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
  {n m j : ℕ} [NeZero n] [NeZero m] {T R K t M C : ℝ}
variable {a : Side} {x : State S n}

def allowance (S : Sym L) (T C : ℝ) := (stress S T C+1)*riskLimit S

omit [DecidableEq L] in
theorem allowance_pos (S : Sym L) (hT : 0 ≤ T) (hC : 0 ≤ C) :
    0 < allowance S T C := by
  have := stress_pos S hT hC
  have := zero_lt_one.trans_le (limit_one S)
  unfold allowance; positivity

namespace Peak
variable (h : Peak a x m T R K j t)

structure Parts (A w : ℝ) : Prop where
  inv : 1/R ≤ A*w^8
  time : K/R ≤ A*w^8
  tilt : x.tiltAt T t j ≤ A*w^8
  gap : h.Q ≤ A*w^8
  loss : h.J ≤ A*w^8
  err₁ : h.err ≤ A*w^8
  err₂ : h.avgErr ≤ A*w^8

include h in
theorem parts (hK : startCost S T ≤ K) (hc : S.MarkedEstimate (room T) C) (hC : 0 ≤ C)
    {w : ℝ} (he : h.total = riskLimit S*w^8) :
    h.Parts (allowance S T C) w := by
  have hh : allowance S T C*w^8 = stress S T C*h.total+h.total := by
    rw [allowance,he]; ring
  have ht := h.total_pos
  have hi := h.first
  have hen := h.energy hK hc hC
  have hp := div_nonneg h.scale.toll h.positive.le
  have hl := h.loss_pos
  have hg := h.gap_pos hK
  have hv := h.tilt_range.1
  have h₁ : h.err ≤ h.total := by
    unfold total; linarith only [one_div_pos.mpr h.positive,h.avg_range.1]
  have h₂ : h.avgErr ≤ h.total := by
    unfold total; linarith only [one_div_pos.mpr h.positive,h.err_range.1]
  constructor <;> linarith only [hh,ht,hi,hen,hp,hl,hg,hv,h₁,h₂]

end Peak

def residualCharge (A C D N : ℝ) := A+(2*C+D)*(A+1)+N

def probeCharge (A C D N P : ℝ) :=
  let B := residualCharge A C D N
  P*(B+B^2)+1

def spreadTest (S : Sym L) (V : ℝ) :=
  ∀ {I : Type} [Fintype I] (p : FiniteLaw I) (f : I → Law L), IsOrderedLaw f → ∀ ρ : Law L,
    p.covariance (fun i => S.coupling (f i) ρ) (fun i => S.coupling (f i) ρ) ≤ V*S.jensenLoss p f

namespace Peak
variable {h : Peak a x m T R K j t} {w A V : ℝ} (r : h.Parts A w)

include r in
theorem Parts.scatter (hV : 0 ≤ V) (hv : spreadTest S V) :
    Grid.scatter (a.flip.gradient x h.small) m j ≤ V*A*w^8 := by
  rw [a.flip.cloud_variance,mul_assoc]
  exact (hv _ _ (a.flip.cloud_order x h.small m j h.time.1.le) _).trans
    (mul_le_mul_of_nonneg_left r.loss hV)

include r in
theorem Parts.velocity (hK : startCost S T ≤ K) (hA : 0 ≤ A) (hw : w ∈ Set.Ioc (0:ℝ) 1)
    (hV : 0 ≤ V) (hv : spreadTest S V)
    {P : ℝ}
    (he : center (a.flip.gradient x h.small) m j-a.gradient x h.small (2*j) ≤ P*(w^4+j/R^2)) :
    K*Width.slope R j ≤
      6*(2*P+3*(V*A+1)+3*gapCost S.markBound*A+3*A+4*guardCost S T*A)*(w^4+j/R^2) := by
  have hw' := hw.1
  have hj : w^4 ≤ w^4+j/R^2 := le_add_of_nonneg_right (by positivity)
  have hu : w^8 ≤ w^4+j/R^2 := (pow_le_pow_of_le_one hw'.le hw.2 (by decide : 4 ≤ 8)).trans hj
  have hi := r.inv.trans (mul_le_mul_of_nonneg_left hu hA)
  have ht := r.tilt.trans (mul_le_mul_of_nonneg_left hu hA)
  have hs := r.scatter hV hv
  rw [show w^8 = (w^4)^2 by ring] at hs
  have hl := (Ramp.simple_sqrt (mul_nonneg hV hA) (by positivity) hs).trans
    (mul_le_mul_of_nonneg_left hj (by positivity))
  have hg := mul_le_mul_of_nonneg_left hi (gapCost_pos S).le
  have hh := h.inverse.trans hi
  have hd := mul_le_mul_of_nonneg_left hh (guard_pos S h.scale.horizon).le
  have hm := h.velocity_bound
  have hgap := h.gap hK
  simp only [div_eq_mul_inv _ (n:ℝ),div_eq_mul_inv _ R] at hm hg hd hgap hh
  linarith only [hm,hgap,he,hl,hg,hh,ht,hd]

end Peak
end Astra.Comp.Side
