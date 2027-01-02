module
public import Visibility.BranchProbe
public import Visibility.ClockUpdate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

variable {a : L → ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
  (ha : Box d b a)


variable {Y : Type*} [Fintype Y] (W : Side L Y) {t : ℝ}

theorem poisson_children {A E : ℝ} {P : ℕ → ℝ} (ht : 0 ≤ t)
    (hs : HasSum (fun k => pois t k * P k) A) (h₀ : P 0 = 0)
    (h : ∀ j : ℕ, |P (j+1)| ≤ (j+1:ℝ)*(exp t*b^j*E)) :
    |A| ≤ t*(exp (t*b)*E) := by
  have he := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one,h₀,mul_zero,sub_zero] at he
  have hh := (SBM.majorant_sum t b 1 E).mul_left t
  simp only [one_pow,mul_one] at hh
  apply le_of_tendsto_of_tendsto he.abs hh
  apply Eventually.of_forall
  intro S
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul,abs_of_nonneg (pois_nonneg ht _)]
  apply (mul_le_mul_of_nonneg_left (h k) (pois_nonneg ht _)).trans_eq
  rw [← mul_assoc,mul_comm (pois t (k+1)),← Nat.cast_one (R := ℝ),← Nat.cast_add,
    pois_next,mul_assoc]

include hw ha in
theorem child_movement (h : Astra.Refines μ ν) (ht : 0 ≤ t) :
    |response M W ht ν μ (entropyTest hd a)| ≤
      t*(exp (t*b)*(branchCost d b (Fintype.card L)*variation M μ ν)) := by
  rw [response_eval]
  have he := (M.bpValue_sum ht ν (W.kernelTest (entropyTest hd a))).sub
    (M.bpValue_sum ht μ (W.kernelTest (entropyTest hd a)))
  simp only [← mul_sub] at he
  apply poisson_children ht he
  · let F := M.test t (k := 0) (W.kernelTest (entropyTest hd a))
    have h₀ (σ : Law L) : (∫ v, F v ∂draws σ 0) = F Fin.elim0 :=
      integral_eq_const (Eventually.of_forall fun x => congrArg F (Subsingleton.elim _ _))
    exact sub_eq_zero.mpr ((h₀ ν).trans (h₀ μ).symm)
  intro j
  apply replace_all ν μ (M.test_cont _ (W.kernelTest (entropyTest hd a)).continuous)
  intro i v
  simp only [inserted_probe_eval M hd ha W]
  exact inserted_probe_bound M hd hw ha W h ht v

theorem response_gap (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν) :
    response M W ht ν μ = gap (W.update M ht hn) (W.update M ht hm) := by
  rw [response,update,update,error_gap _ _ _ hn,error_gap _ _ _ hm]
  unfold gap
  abel

include hw in
theorem signal_movement {S : Finset (L → ℝ)} (hs : ∀ a ∈ S, Box d b a)
    (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν) (h : Astra.Refines μ ν) :
    signal hd S (gap (W.update M ht hn) (W.update M ht hm)) ≤
      S.card*(t*(exp (t*b)*(branchCost d b (Fintype.card L)*variation M μ ν))) := by
  have hc (i : L) : gap (W.update M ht hn) (W.update M ht hm) (position i) = 0 :=
    sub_eq_zero.mpr ((W.update_prior M ht hn i).trans (W.update_prior M ht hm i).symm)
  simp only [signal,hc,abs_zero,Finset.sum_const_zero,zero_add]
  rw [← response_gap M W ht hm hn]
  apply (Finset.sum_le_sum fun a ha => child_movement M hd hw (hs a ha) W h ht).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul]

end Ordered
end Visibility
