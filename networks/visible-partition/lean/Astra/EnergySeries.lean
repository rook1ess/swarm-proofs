module

public import Astra.TensorSeries

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {L : Type} [Fintype L]
def mismatch (i : L) (v : Msg L) := 1-v.val i

theorem mismatch_test (i : L) : SampleTest 1 (mismatch i) := by
  classical
  let a (j : L) := if i=j then (0:ℝ) else 1
  have he (v : Msg L) : mismatch i v = ∑ j, v.val j*a j := by
    have hv j : v.val j*a j = v.val j - (if i=j then v.val j else 0) := by
      unfold a; split <;> ring
    simp [hv,Finset.sum_sub_distrib,v.property.2,mismatch]
  rw [funext he]
  exact .step (fun j _ => a j) fun j => .zero _ (by unfold a; split <;> norm_num)

theorem gap_cont (μ ν : Law L) {f : Msg L → Msg L → ℝ}
    (h : Continuous (Function.uncurry f)) : Continuous (fun u => gapEval μ ν (f u)) := by
  have he (ρ : Law L) := continuous_parametric_integral_of_continuous
    (μ := ρ.toMeasure) h isCompact_univ
  simp only [Measure.restrict_univ] at he
  exact (he μ).sub (he ν)

theorem gap_const (μ ν : Law L) (c : ℝ) : gapEval μ ν (fun _ => c) = 0 := by
  simp [gapEval]

namespace Sym
variable [Nontrivial L] (S : Sym L)
def normalLink (u v : Msg L) := 1-(1-S.share)*tensor mismatch u v

theorem link_normal (u v : Msg L) : S.link u v = S.upper*S.normalLink u v := by
  have he : tensor mismatch u v = 1-∑ i, u.val i*v.val i := by
    simp [tensor,FiniteLaw.expect,Msg.dist,mismatch,mul_sub,Finset.sum_sub_distrib,u.property.2]
  have hh := (one_pos.trans_le S.upper_ge).ne'
  rw [normalLink,he,mul_sub,mul_one,← mul_assoc,mul_sub S.upper 1 S.share,mul_one,share,mul_div_cancel₀ _ hh]
  unfold link upper lower; ring

theorem normal_pos (u v : Msg L) : 0 < S.normalLink u v :=
  pos_of_mul_pos_right ((S.link_pos u v).trans_eq (S.link_normal _ _))
    (one_pos.trans_le S.upper_ge).le

theorem normal_cont : Continuous (Function.uncurry fun u v => Λ (S.normalLink u v)) := by
  have h : Continuous (Function.uncurry S.normalLink) :=
    continuous_const.sub (continuous_const.mul (tensor_cont mismatch_test))
  exact ((h.mul (h.log fun z => (S.normal_pos _ _).ne')).sub h).add continuous_const

def linearPrice := -(S.upper*Real.log S.upper)*(1-S.share)

theorem price_split (u v : Msg L) : Λ (S.link u v) = Λ S.upper +
    (S.upper*Λ (S.normalLink u v) + S.linearPrice*tensor mismatch u v) := by
  rw [link_normal,Λ_mul (one_pos.trans_le S.upper_ge) (S.normal_pos _ _)]
  unfold linearPrice normalLink
  ring

theorem mixed_price (μ ν : Law L) (u : Msg L) :
    gapEval μ ν (fun v => Λ (S.link u v)) =
    S.upper*gapEval μ ν (fun v => Λ (S.normalLink u v)) +
    S.linearPrice*gapEval μ ν (tensor mismatch u) := by
  have hp : Continuous (fun v => S.normalLink u v) :=
    continuous_const.sub (continuous_const.mul (tensor_one mismatch_test u).cont)
  have hc : Continuous (fun v => Λ (S.normalLink u v)) :=
    ((hp.mul (hp.log fun v => (S.normal_pos u v).ne')).sub hp).add continuous_const
  have hm := (tensor_one mismatch_test u).cont
  rw [← (linear_gap μ ν) _ _ hc hm]
  simp_rw [price_split]
  rw [(linear_gap μ ν).plus continuous_const
    (show Continuous (fun v => S.upper*Λ (S.normalLink u v)+S.linearPrice*tensor mismatch u v)
      from (continuous_const.mul hc).add (continuous_const.mul hm)),gap_const,zero_add]

def energyCost := S.upper*(1-(1-S.share)*S.testBase^2)⁻¹+|S.linearPrice| * S.testBase^2

theorem energyCost_pos : 0 < S.energyCost := by
  have := one_pos.trans_le S.upper_ge
  have := sub_pos.mpr S.base_energy
  unfold energyCost
  positivity

theorem mixed_bound (μ ν ξ ζ : Law L) :
    |gapEval μ ν (fun u => gapEval ξ ζ (fun v => Λ (S.link u v)))| ≤
      S.energyCost*(sizeAt S.testBase (gapEval μ ν)*sizeAt S.testBase (gapEval ξ ζ)) := by
  have ht := sub_pos.mpr S.share_range.2
  have hs : |1-S.share| < 1 := by rw [abs_of_pos ht]; linarith [S.share_range.1]
  have hp := one_pos.trans S.base_gt
  have hb := (limited_gap μ ν).attain S.base_gt.le
  have hc := (limited_gap ξ ζ).attain S.base_gt.le
  have he := tensor_log_bound mismatch_test (limited_gap μ ν) (limited_gap ξ ζ) hs hb hc hp.le
    (by rw [abs_of_pos ht]; exact S.base_energy)
  rw [abs_of_pos ht] at he
  have h₁ := tensor_bound mismatch_test (linear_gap μ ν) (linear_gap ξ ζ) hb hc hp.le 1
  simp only [pow_one] at h₁
  simp_rw [mixed_price]
  rw [linear_gap μ ν _ _ (gap_cont ξ ζ S.normal_cont) (gap_cont ξ ζ (tensor_cont mismatch_test))]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (one_pos.trans_le S.upper_ge)]
  apply (add_le_add (mul_le_mul_of_nonneg_left he (one_pos.trans_le S.upper_ge).le)
    (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))).trans_eq
  unfold energyCost
  ring

end Sym
end Astra
