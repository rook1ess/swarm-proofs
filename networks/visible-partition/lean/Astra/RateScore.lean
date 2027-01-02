module

public import Astra.SmoothTime
public import Astra.RateBend
public import Astra.WidthRegular

@[expose] public section
noncomputable section
namespace Astra.Comp
open Grid Supply Binary Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
  {n m j : ℕ} [NeZero n] [NeZero m] {T R K t M C : ℝ}

structure Scale (S : Sym L) (n m : ℕ) (T R K : ℝ) : Prop where
  horizon : 0 ≤ T
  large : 2 ≤ n
  regular : S.regular n T
  root : 12 ≤ R
  square : R^2 = n
  grid : (2*T+1)*n ≤ m
  toll : 0 ≤ K

def room (T : ℝ) := 10*(T+1)
def guardCost (S : Sym L) (T : ℝ) := Ramp.weight S.markBound T

omit [DecidableEq L] in
theorem guard_pos (S : Sym L) (ht : 0 ≤ T) : 0 < guardCost S T := by
  have := S.markBound_pos
  unfold guardCost Ramp.weight; positivity

theorem scale_pos (n : ℕ) [NeZero n] : 0 < (n:ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

theorem scale_one (n : ℕ) [NeZero n] : 1 ≤ (n:ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

namespace State
variable (x : State S n)

def base (T t : ℝ) := 2*t+x.mass-2*T
def reach (T t : ℝ) (j : ℕ) := Ramp.offset n (x.base T t) j
def priceAt (T t : ℝ) := Ramp.charge (guardCost S T) n (x.base T t)
def tiltAt (T t : ℝ) (j : ℕ) := Ramp.rate (guardCost S T) (x.reach T t j)

omit [DecidableEq L] in
theorem reach_eq : x.reach T t j = 2*t+x.mass-2*T+2*j*unitRate n := by
  unfold reach base Ramp.offset unitRate; ring

omit [NeZero m] in
theorem controlled (h : Scale S n m T R K) (ht : 0 ≤ t) (he : x.reach T t j ≤ 1) :
    j ≤ m ∧ ∀ i ≤ 3*j+1, Fits (room T) t (x.supply.noise n i) := by
  rw [x.reach_eq] at he
  have hp := h.horizon
  have hb := x.mass_pos
  have hl := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (unitRate_pos n).le
  constructor
  · have hh : (j:ℝ) /n ≤ 2*T+1 := by
      rw [div_eq_mul_one_div]
      change (j:ℝ)*unitRate n ≤ _
      linarith only [he,ht,hb,hl]
    exact_mod_cast ((div_le_iff₀ (scale_pos n)).mp hh).trans h.grid
  intro i hi
  refine ⟨by unfold room; positivity,ht,?_⟩
  rw [noise_mass]
  change t+(x.mass+i*unitRate n) ≤ room T
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (unitRate_pos n).le
  push_cast at hh
  unfold room
  linarith only [hh,hb,he,ht,hp,unitRate_le n]

end State

namespace Side
variable (a : Side) (x : State S n)

def score (m : ℕ) [NeZero m] (T R K : ℝ) (j : ℕ) (t : ℝ) :=
  a.line x t (2*j) - a.flip.smoothLine x m t j -
    (x.priceAt T t j + Width.toll R K j) - n*(K/R)*t

theorem score_cont (h : Scale S n m T R K) (j : ℕ) :
    ContinuousOn (a.score x m T R K j) (Set.Icc 0 T) := by
  have hc : Continuous (fun u => x.priceAt T u j + Width.toll R K j) := by
    unfold State.priceAt State.base Ramp.charge Ramp.cost Ramp.offset
    fun_prop
  exact (((continuousOn_const.mul (a.raw_cont x h.regular _)).sub
    (a.flip.smoothLine_cont x m j h.regular)).sub hc.continuousOn).sub
    (continuousOn_const.mul continuousOn_id)

theorem score_cap (h : Scale S n m T R K) (ht : t ∈ Set.Icc 0 T) :
    a.score x m T R K j t ≤ (x.reach T t j+2*T-2*t)*S.markBound +
      4*n*t*S.markBound - x.priceAt T t j := by
  have hr := S.regular_down h.regular ht.2
  have hi := a.flip.increments x ht.1 hr
  have hs : Shape (a.flip.line x t) (diffSeq (a.flip.line x t)) S.markBound :=
    ⟨⟨hi.1.1,hi.2⟩,fun _ => le_rfl,fun i => hi.1.1 (Nat.le_succ i)⟩
  have hh := spline_tangent m j hs
  have ha := (abs_le.mp (a.raw_init x (2*j))).2
  have hb := (abs_le.mp (a.raw_lip x ht.1 hr (2*j))).2
  have hc := (abs_le.mp (a.flip.raw_lip x ht.1 hr (2*j))).1
  have he : a.line x t (2*j)-a.flip.line x t (2*j) ≤
      (x.reach T t j+2*T-2*t)*S.markBound + 4*n*t*S.markBound := by
    rw [line,line,← mul_sub,x.reach_eq]
    have h₀ : a.raw x t (2*j)-a.flip.raw x t (2*j) ≤
        (x.mass+2*j*unitRate n)*unitRate n*S.markBound+4*t*S.markBound := by
      push_cast at ha
      linarith only [ha,hb,hc]
    apply (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _)).trans_eq
    have := scale_pos n
    unfold unitRate
    field_simp
    ring
  have hp := h.toll
  have hv : 0 < R := by linarith [h.root]
  have hu := (Width.toll_bound hv hp j).1
  have ht' := ht.1
  have hh' : 0 ≤ (n:ℝ)*(K/R)*t := by positivity
  unfold score smoothLine
  linarith only [he,hu,hh',hh]

end Side
end Astra.Comp
