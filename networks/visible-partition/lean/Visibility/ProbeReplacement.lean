module
public import Visibility.BinaryProbe

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable [DecidableEq L] (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (D : Dual L) {δ s : ℝ}

def costTest {Y : Type*} [Fintype Y] (H : Side L Y) : C(Msg L,ℝ) := ⟨H.cost,H.cost_cont⟩

omit [DecidableEq L] in
theorem cost_identity (a : Admissible d b s g) :
    (1+s) • costTest (binarySide a) =
      s • entropyTest a.hd g + entropyTest a.hd (offset s g) := by
  ext u
  rw [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,
    smul_eq_mul,entropyTest_eval _ a.hg,entropyTest_eval _ a.ho]
  exact binary_cost a u

omit [Fintype L] [DecidableEq L] in
theorem offset_small (h : Box d b g) (hd : 0 < d) (hs : 0 ≤ s) :
    nearOne (s*(b+1)) (offset s g) := by
  intro a
  have hp := hd.trans_le (h a).1
  rw [offset,add_sub_cancel_left,abs_mul,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith [(h a).2])) hs

omit [DecidableEq L] in
theorem small_parameter (h₁ : d < 1) (h₂ : 1 < b) (r : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ d ≤ 1-s*(b+1) ∧ 1+s*(b+1) ≤ b ∧
      neutralCost d r (Fintype.card L)*s*(b+1)^2 ≤ ε := by
  let C := neutralCost d r (Fintype.card L)
  have hc : 0 ≤ C := by unfold C neutralCost;positivity
  have hp : 0 < b+1 := by linarith
  let s := min ((1-d)/(b+1)) (min ((b-1)/(b+1)) (ε/(C*(b+1)^2+1)))
  have hs : 0 < s := lt_min (div_pos (by linarith) hp)
    (lt_min (div_pos (by linarith) hp) (by positivity))
  have a := (le_div_iff₀ hp).mp (show s ≤ (1-d)/(b+1) from min_le_left _ _)
  have e := (le_div_iff₀ hp).mp (show s ≤ (b-1)/(b+1) from
    (min_le_right _ _).trans (min_le_left _ _))
  have f := (le_div_iff₀ (by positivity : 0 < C*(b+1)^2+1)).mp
    (show s ≤ ε/(C*(b+1)^2+1) from (min_le_right _ _).trans (min_le_right _ _))
  exact ⟨s,hs,by linarith only [a],by linarith only [e],by
    change C*s*(b+1)^2 ≤ ε;linarith only [f,hs]⟩

include hb hr in
theorem replace_cost (a : Admissible d b s g) (hl : d ≤ 1-s*(b+1)) (hu : 1+s*(b+1) ≤ b)
    {ε : ℝ} (he : neutralCost d r (Fintype.card L)*s*(b+1)^2 ≤ ε) :
    |D (entropyTest hd g)| ≤ ε*radius D hd b r + ((1+s)/s)*|D (costTest (binarySide a))| := by
  have hp := a.hs
  have hbp := hd.trans_le hb
  have h := quadratic_probe hd hb hr D (by positivity) hl hu (offset_small a.hg hd hp.le)
  have eq := congrArg D (cost_identity a)
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at eq
  have ht := abs_sub_le ((1+s)*D (costTest (binarySide a))) 0 (D (entropyTest hd (offset s g)))
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 1+s),
    show (1+s)*D (costTest (binarySide a))-D (entropyTest hd (offset s g)) =
      s*D (entropyTest hd g) from (eq_sub_iff_add_eq.mpr eq.symm).symm,
    abs_mul,abs_of_pos hp] at ht
  have hr' := mul_le_mul_of_nonneg_right he (radius_nonneg D hd hb hr)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,← mul_assoc s ((1+s)/s),mul_div_cancel₀ _ hp.ne']
  linarith only [ht,h,mul_le_mul_of_nonneg_left hr' hp.le]

end ReplicaMetric
end Visibility
