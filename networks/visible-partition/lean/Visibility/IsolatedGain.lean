module
public import Visibility.CommonInterior

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable [Nonempty L] [DecidableEq L] {ρ : ℝ} {z u : Msg L}

variable {J : Type*} [Fintype J] (H : Side L J) {s U : ℝ}


omit [DecidableEq L] [Nonempty L] in
theorem empty_event (ht : 0 ≤ t) (hm : M.HasPrior μ) (v : Children L 0)
    {F : Msg L → ℝ} (hf : Continuous F) (hp : ∀ x, 0 ≤ F x) :
    exp (-t)*M.mass t v*F (M.root t v) ≤ ∫ u, F u ∂(M.updateLaw ht hm).toMeasure := by
  have hs := (M.series ht hm hf).sum
  have hh := (hs.summable.le_tsum 0 (fun k _ => mul_nonneg (pois_nonneg ht k)
    (integral_nonneg (fun x => mul_nonneg (M.mass_pos t x).le (hp _))))).trans_eq hs.tsum_eq
  have he (u : Children L 0) : M.test t F u = M.test t F v :=
    congrArg _ (Subsingleton.elim _ _)
  rw [funext he,integral_const,probReal_univ,one_smul,
    show pois t 0 = exp (-t) by simp [pois],SBM.test,← mul_assoc] at hh
  exact hh

omit [DecidableEq L] [Nonempty L] in
theorem gain_cont (f : C(Msg L,ℝ)) : Continuous (fun u => gain W u f) :=
  (W.test_cont f.continuous).sub f.continuous

omit [DecidableEq L] [Nonempty L] in
theorem gain_fuse (μ : Law L) (f : C(Msg L,ℝ)) :
    gap (H.fuse (W.fuse μ)) (W.fuse μ) f =
      ∫ u, W.test (fun z => gain H z f) u ∂μ.toMeasure := by
  rw [gap_eval,Side.fuse_eval H _ f.continuous,← integral_sub
    (compact_int (H.test_cont f.continuous)) (compact_int f.continuous)]
  exact W.fuse_eval μ (gain_cont H f)

omit [DecidableEq L] [Nonempty L] in
theorem test_nonnegative (u : Msg L) (hf : Supported f) :
    0 ≤ W.test (fun z => gain H z f) u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (W.weight_pos _ _).le (gain_nonnegative H _ hf)

omit [DecidableEq L] [Nonempty L] in
theorem gain_isolated (ht : 0 ≤ t) (hm : M.HasPrior μ) (v : Children L 0)
    (hf : Supported f) :
    exp (-t)*M.mass t v*W.test (fun z => gain H z f) (M.root t v) ≤
      gap (H.fuse (W.update M ht hm)) (W.update M ht hm) f := by
  rw [Side.update,gain_fuse]
  exact empty_event M ht hm v (W.test_cont (gain_cont H f)) (fun u => test_nonnegative W H u hf)

omit [DecidableEq L] [Nonempty L] in
theorem empty_weight (t : ℝ) (v : Children L 0) (i : L) :
    M.mass t v*(M.root t v).val i = M.w t i := by
  rw [M.root_weight]
  simp [SBM.star,SBM.w]

omit [DecidableEq L] [Nonempty L] in
theorem empty_interior (T : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Set.Icc (0:ℝ) T, ∀ v : Children L 0,
      ρ ≤ M.mass t v ∧ deep (ρ/exp T) (M.root t v) := by
  obtain ⟨a,ha,h⟩ := uniform_empty M T
  obtain ⟨b,_,hu⟩ := M.bound
  refine ⟨a,ha,?_⟩
  intro t ht v
  have hv := M.mass_upper hu ht.1 v
  rw [pow_zero,mul_one] at hv
  have hw := hv.trans (exp_le_exp.mpr ht.2)
  have hi (i : L) := (h t ht i).1.trans_eq (empty_weight M t v i).symm
  constructor
  · let i := Classical.choice M.inhabited
    exact (hi i).trans (mul_le_of_le_one_right (M.mass_pos _ _).le
      (Pin.weight_le (state (M.root t v)) i))
  intro i
  rw [div_le_iff₀ (exp_pos _),mul_comm]
  exact (hi i).trans (mul_le_mul_of_nonneg_right hw ((M.root t v).property.1 i))

end Ordered
end Visibility
