module
public import Visibility.CriticalBP
public import Visibility.EdgeMoment

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real (exp log cosh)
namespace Critical

theorem log_cosh_strict {x : ℝ} (hx : x ≠ 0) : log (cosh x) < x^2 / 2 := by
  rw [Real.log_lt_iff_lt_exp (Real.cosh_pos _)]
  let y := x/2
  have hy : y ≠ 0 := div_ne_zero hx (by norm_num)
  rw [show x = 2*y by unfold y; ring,Real.cosh_two_mul]
  have hb := pow_le_pow_left₀ (Real.cosh_pos y).le (Real.cosh_le_exp_half_sq y) 2
  rw [sq (exp _),← Real.exp_add,add_halves] at hb
  have he : 1 < exp (y^2) := Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero hy)
  rw [show (2*y)^2/2 = y^2+y^2 by ring,Real.exp_add]
  nlinarith [Real.cosh_sq_sub_sinh_sq y,sq_pos_of_ne_zero (sub_ne_zero.mpr he.ne')]

def gap (c : ℝ) := if c = 0 then 1 else (c^2 / 2 - log (cosh c))/2

theorem gap_pos (c : ℝ) : 0 < gap c := by
  unfold gap
  split
  · norm_num
  · rename_i h
    exact half_pos (sub_pos.mpr (log_cosh_strict h))

/-- A finite collection of exponential tilts covers every overlap bounded
away from zero. The strict gap is essential at the critical density. -/
theorem tilt_cover {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ℝ, ∀ x : ℝ, |x| ≤ 1 → ε < |x| →
      ∃ c ∈ T, x^2/2 < c*x - log (cosh c) - gap c := by
  let K := Set.Icc (-1 : ℝ) 1 ∩ {x : ℝ | ε ≤ |x|}
  let U := fun c : ℝ => {x : ℝ | x^2/2 < c*x - log (cosh c) - gap c}
  have hk : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hu (c) : IsOpen (U c) :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hK : K ⊆ ⋃ c, U c := by
    intro x hx
    have hn : x ≠ 0 := abs_pos.mp (hε.trans_le hx.2)
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    change x^2/2 < x*x - log (cosh x) - gap x
    rw [gap,ite_eq_right hn]
    linarith [log_cosh_strict hn]
  obtain ⟨T,hT⟩ := hk.elim_finite_subcover U hu hK
  refine ⟨T,fun x hx he => ?_⟩
  obtain ⟨c,hc,h⟩ := Set.mem_iUnion₂.mp (hT ⟨abs_le.mp hx,he.le⟩)
  exact ⟨c,hc,h⟩

variable {n : ℕ}

def R (x y : Bits n) := (∑ i, sign (x i)*sign (y i)) / n

theorem R_le (x y : Bits n) : |R x y| ≤ 1 := by
  by_cases hn : n = 0
  · subst n; simp [R]
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hn)
  rw [R,abs_div,abs_of_pos hn',div_le_iff₀ hn',one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])

theorem one_mgf (a : Bool) (c : ℝ) :
    fair.expect (fun b => exp (c * (sign a * sign b))) = cosh c := by
  rw [fair_mean,Real.cosh_eq]
  cases a <;> simp [sign,add_comm]

def tilt (c : ℝ) (x y : Bits n) := exp (n * (c * R x y - log (cosh c)))

theorem tilt_mean (hn : 0 < (n:ℝ)) (x : Bits n) (c : ℝ) :
    (signs (Fin n)).expect (tilt c x) = 1 := by
  have he (y : Bits n) : tilt c x y = (∏ i, exp (c*(sign (x i)*sign (y i)))) /
      cosh c ^ n := by
    rw [tilt,mul_sub,Real.exp_sub,Real.exp_nat_mul (log (cosh c)) n,Real.exp_log (Real.cosh_pos _),
      ← Real.exp_sum,← Finset.mul_sum]
    rw [R,mul_left_comm,mul_div_cancel₀ _ hn.ne']
  rw [funext he,expect_div,signs,expect_pi_product _ (fun i b => exp (c*(sign (x i)*sign b)))]
  simp only [one_mgf,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact div_self (pow_ne_zero _ (Real.cosh_pos _).ne')

def budget (T : Finset ℝ) (n : ℕ) := ∑ c ∈ T, exp (-(n*gap c))

theorem budget_zero (T : Finset ℝ) : Tendsto (budget T) atTop (𝓝 0) := by
  have h (c : ℝ) : Tendsto (fun n : ℕ => exp (-(n*gap c))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
      (gap_pos c))
  unfold budget
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum T (fun c _ => h c)

theorem tail_mean {ε : ℝ} {T : Finset ℝ}
    (ht : ∀ x : ℝ, |x| ≤ 1 → ε < |x| → ∃ c ∈ T, x^2/2 < c*x - log (cosh c) - gap c)
    (hn : 0 < (n:ℝ)) (x : Bits n) :
    (signs (Fin n)).expect (fun y => hit (fun z => ε < |R x z|) y *
      exp (n*(R x y)^2/2)) ≤ budget T n := by
  have hh (y : Bits n) :
      hit (fun z => ε < |R x z|) y * exp (n*(R x y)^2/2) ≤
        ∑ c ∈ T, exp (-(n*gap c)) * tilt c x y := by
    have he (c : ℝ) : 0 ≤ exp (-(n*gap c)) * tilt c x y :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    unfold hit
    split
    · rename_i h
      obtain ⟨c,hc,hl⟩ := ht _ (R_le x y) h
      apply le_trans _ (Finset.single_le_sum (fun c _ => he c) hc)
      rw [one_mul,tilt,← Real.exp_add,Real.exp_le_exp]
      linarith [mul_lt_mul_of_pos_left hl hn]
    · rw [zero_mul]
      exact Finset.sum_nonneg fun _ _ => he _
  apply (expect_mono _ hh).trans_eq
  simp only [expect_sum,expect_mul_left,tilt_mean hn,mul_one,budget]

end Critical
end Visibility
