module

public import Astra.FiniteOrder

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory Filter
variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
  {D : Evaluator L} {T t U : ℝ} {μ ν : Law L}

theorem read_limited (ht : 0 ≤ t) (μ : Law L) : Limited (S.readValue t μ) := by
  refine ⟨S.read_linear ht μ,Real.exp (t*S.upper-t),?_⟩
  intro f hf hb
  apply pois_sandwich ht (S.read_sum ht μ ⟨f,hf⟩) (pois_power t S.upper)
  intro k
  rw [response,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := S.upper^k)
    (Eventually.of_forall fun u => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  rw [tested,norm_mul,Real.norm_eq_abs (S.norm u),abs_of_pos (S.norm_pos _)]
  exact (mul_le_of_le_one_right (S.norm_pos _).le (by rw [Real.norm_eq_abs]; exact hb _)).trans
    (S.norm_upper _)

def remainderEval (D : Evaluator L) (t : ℝ) (μ ν : Law L) : Evaluator L :=
  fun f => D f - S.readGap t μ ν f

theorem remainder_limited (hd : Limited D) (ht : 0 ≤ t) (μ ν : Law L) :
    Limited (S.remainderEval D t μ ν) :=
  hd.diff ((S.read_limited ht μ).diff (S.read_limited ht ν))

def improveCost (T : ℝ) := 1+S.upper*S.residualRate+Real.exp (T*S.upper)*(T*S.upper)

theorem improveCost_ge (hT : 0 ≤ T) : 1 ≤ S.improveCost T := by
  have := one_pos.trans_le S.upper_ge
  have := one_pos.trans S.residual_gt
  unfold improveCost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

variable [DecidableEq L]

theorem improves_read (hd : Limited D) (ht : t ∈ Set.Icc (0:ℝ) T)
    (hm : ∀ f, Continuous f → |gapEval μ ν f| ≤ |D f|)
    (he : sizeAt S.residualRate (S.remainderEval D t μ ν) ≤ U) :
    S.Improves D (S.improveCost T) U := by
  intro j A ha hb
  have hr := S.remainder_limited hd ht.1 μ ν
  obtain ⟨M,hM⟩ := hr.2
  have hr' := hr.attain S.residual_gt.le
  have hz := hr'.nonneg.trans (he.trans ha)
  have h₁ := S.upgrade hr.1 hM S.residual_gt.le S.floor_gt.le S.residual_retry
    (hr'.weaken (he.trans ha) (one_pos.trans S.residual_gt).le le_rfl)
  have hg : S.TestedBound (gapEval μ ν) A (S.exponent j) := by
    intro x k f hf
    exact (hm _ (S.weight_cont x hf.cont)).trans (hb x k f hf)
  have h₂ := S.read_contract ht.1 hz (S.floor_gt.trans_le (S.exponent_lower j)) hg
  have hh := one_pos.trans_le S.upper_ge
  have hh' := one_pos.trans S.residual_gt
  have hT := ht.1.trans ht.2
  have hf := one_pos.trans S.floor_gt
  have hp := hf.trans_le (S.exponent_lower j)
  have hc : Real.exp (t*S.upper-t)*(t*S.upper) ≤ Real.exp (T*S.upper)*(T*S.upper) := by
    have hpos := ht.1
    apply mul_le_mul _ (mul_le_mul_of_nonneg_right ht.2 hh.le) (by positivity) (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr ((sub_le_self _ ht.1).trans (mul_le_mul_of_nonneg_right ht.2 hh.le))
  have hl := TestedBound.weaken S h₁ le_rfl hf.le (S.exponent_lower (j+1))
  have hn : 0 ≤ S.share+(1-S.share)*S.exponent j :=
    add_nonneg S.share_range.1.le (mul_nonneg (by linarith [S.share_range.2]) hp.le)
  have hu := TestedBound.weaken S h₂ (mul_le_mul_of_nonneg_right hc hz) hn (S.exponent_step j)
  intro x k f h
  have htri (u v : ℝ) : |u| ≤ |u-v| + |v| := by simpa only [sub_zero] using abs_sub_le u v 0
  apply (htri _ (S.readGap t μ ν (S.weightTest x f))).trans
  apply (add_le_add (hl x k f h) (hu x k f h)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hf.trans_le (S.exponent_lower _)).le _)
  unfold improveCost
  linarith only [hz]

end Astra.Sym
