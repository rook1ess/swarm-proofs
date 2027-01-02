module
public import Visibility.ComponentVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open BoundedContinuousFunction

variable {p : FiniteLaw I} (hp : ∀ i, 0 < p.weight i)
  (H : I → Side L Y) [NeZero n] (Q : FiniteLaw (Labels n L))

theorem site_mixture_condition (F : Eval (Labels n L)) :
    condition (site (mixture hp H) n).kernel F Q =
    p.expect fun j => condition (site (H j) n).kernel F Q := by
  simp only [site,randomMark,mixture_condition]
  rw [swap_expect p]
  exact expect_congr _ fun i => mixture_condition Q hp (fun j => along (H j) (SBM.labelsAt n i)) F

theorem site_mixture_info :
    (site (mixture hp H) n).info Q = p.expect fun j => (site (H j) n).info Q := by
  simp only [site,randomMark,mixture_info]
  rw [swap_expect p]
  exact expect_congr _ fun i => mixture_info Q hp (fun j => along (H j) (SBM.labelsAt n i))

variable [DecidableEq I] (i : I)
def share (p : FiniteLaw I) (i : I) := p.weight i/2

include hp in
omit [DecidableEq I] in
theorem share_bounds : 0 < share p i ∧ share p i < 1 :=
  ⟨half_pos (hp i),by unfold share;linarith only [Pin.weight_le p i]⟩

include hp in
theorem leftover_pos (j : I) : 0 < p.weight j - if i=j then share p i else 0 := by
  split
  · rename_i h
    subst j;unfold share;linarith only [hp i]
  · simpa using hp j

def remainderLaw : FiniteLaw I where
  weight j := (p.weight j-(if i=j then share p i else 0))/(1-share p i)
  nonneg j := (div_pos (leftover_pos hp i j) (sub_pos.mpr (share_bounds hp i).2)).le
  total := by
    rw [← Finset.sum_div,Finset.sum_sub_distrib,p.total]
    simpa using div_self (sub_pos.mpr (share_bounds hp i).2).ne'

theorem remainder_full (j : I) : 0 < (remainderLaw hp i).weight j :=
  div_pos (leftover_pos hp i j) (sub_pos.mpr (share_bounds hp i).2)

theorem mixture_split (f : I → ℝ) :
    p.expect f = share p i*f i+(1-share p i)*(remainderLaw hp i).expect f := by
  have he (j) : (1-share p i)*((remainderLaw hp i).weight j*f j) =
      p.weight j*f j-(if i=j then share p i else 0)*f j := by
    rw [← mul_assoc,remainderLaw,mul_div_cancel₀ _ (sub_pos.mpr (share_bounds hp i).2).ne',sub_mul]
  rw [expect,expect,Finset.mul_sum]
  simp only [he,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  ring

theorem contains_mark : Contains (H i) (mixture (remainder_full hp i) H) (mixture hp H) (share p i) := by
  intro m _
  refine ⟨?_,?_,(share_bounds hp i).1,(share_bounds hp i).2.le⟩
  · intro S F
    rw [site_mixture_condition,site_mixture_condition _ _ S]
    exact mixture_split hp i _
  · intro S
    rw [site_mixture_info,site_mixture_info _ _ S]
    exact mixture_split hp i _

end MarkFlow
end Visibility
