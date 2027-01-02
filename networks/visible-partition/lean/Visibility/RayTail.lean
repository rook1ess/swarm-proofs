module
public import Visibility.ExponentialRay

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MonoRay
open MeasureTheory Real
variable {I : Type*} [Fintype I] {a x : I → ℝ} {s ε : ℝ} {S : Finset ℕ} {p : ℕ → ℝ}

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  (D : C(X,ℝ) →L[ℝ] ℝ) {F G : ℝ → C(X,ℝ)}

variable (g : I → ℝ) (B : I → C(X,ℝ)) (hb : ∀ i v, 0 < B i v)

variable (hi : ∃ i, g i = 0) (hg : ∀ i, g i ≤ 0)


def leading : C(X,ℝ) := ∑ i, if g i = 0 then B i else 0

omit [CompactSpace X] in
theorem leading_eval (v : X) :
    leading g B v = ∑ i, if g i = 0 then B i v else 0 := by
  rw [leading,ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : g i = 0 <;> simp [h]

include hb hi in
omit [CompactSpace X] in
theorem leading_pos (v : X) : 0 < leading g B v := by
  obtain ⟨j,hj⟩ := hi
  rw [leading_eval]
  apply Finset.sum_pos' _ ⟨j,Finset.mem_univ _,by rw [ite_eq_left hj];exact hb j v⟩
  intro i _
  split
  · exact (hb i v).le
  exact le_rfl

def part (i : I) : C(X,ℝ) :=
  if g i = 0 then 0 else B i * Ring.inverse (leading g B)

def tail (n : ℕ) (v : X) (i : I) := exp (g i)^n * part g B i v

include hb hi in
omit [CompactSpace X] in
theorem tail_nonneg (n : ℕ) (v : X) (i : I) : 0 ≤ tail g B n v i := by
  apply mul_nonneg (pow_pos (exp_pos _) _).le
  unfold part
  split
  · exact le_rfl
  rw [ContinuousMap.mul_apply,inverse_value _ (leading_pos g B hb hi)]
  exact mul_nonneg (hb i v).le (inv_pos.mpr (leading_pos g B hb hi v)).le

include hg in
theorem part_limit (i : I) : Tendsto (fun n : ℕ => exp (g i)^n*‖part g B i‖) atTop (𝓝 0) := by
  rcases (hg i).eq_or_lt with he|he
  · simp [part,he]
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (g i)).le
    (exp_lt_one_iff.mpr he)).mul_const ‖part g B i‖
  rwa [zero_mul] at hh

include hg in
theorem tail_small : ∃ n : ℕ, ∀ v, ∑ i, tail g B n v i ≤ 1/2 := by
  have hh := tendsto_finsetSum Finset.univ (fun i _ => part_limit g B hg i)
  simp only [Finset.sum_const_zero] at hh
  obtain ⟨n,hn⟩ := (hh.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).exists
  refine ⟨n,fun v => le_trans (Finset.sum_le_sum fun i _ => ?_) hn.le⟩
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((part g B i).norm_coe_le_norm v)) (pow_pos (exp_pos _) n).le

end MonoRay
end Visibility
