module
public import Visibility.RankOneRows

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open MeasureTheory Real Ordered
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {t : ℝ} {k : ℕ}
  (h : ¬ Rich M)


theorem field_center (a : L) : M.field a M.centre = M.degree a := by
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

include h

theorem rank_one_child (t : ℝ) (i : Fin (k+1)) (v : Children L k)
    (f : Msg L → ℝ) (u : Msg L) (b : L) :
    M.test t f (insertChild i u v) =
      M.field b u/M.degree b*M.test t f (insertChild i M.centre v) := by
  let c := M.field b u/M.degree b
  have hc : 0 < c := div_pos (M.field_pos b u) (M.degree_pos b)
  have hs (a : L) : M.star t a (insertChild i u v) =
      c * M.star t a (insertChild i M.centre v) := by
    rw [star_insert,star_insert,M.field_center,M.rank_one_field h a b u,mul_left_comm]
  have hm : M.mass t (insertChild i u v) = c*M.mass t (insertChild i M.centre v) := by
    rw [mass,mass,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => hs _
  have hr : M.root t (insertChild i u v) = M.root t (insertChild i M.centre v) := by
    apply Subtype.ext
    funext a
    change M.star t a _/M.mass t _ = M.star t a _/M.mass t _
    rw [hs,hm,mul_div_mul_left _ _ hc.ne']
  rw [test,test,hr,hm,mul_assoc]

theorem rank_one_single (t : ℝ) (i : Fin (k+1)) (v : Children L k) (f : Msg L → ℝ)
    (hm : M.HasPrior μ) :
    ∫ u, M.test t f (insertChild i u v) ∂μ.toMeasure =
      M.test t f (insertChild i M.centre v) := by
  obtain ⟨b⟩ := M.inhabited
  rw [funext (fun u => M.rank_one_child h t i v f u b)]
  rw [integral_mul_const,integral_div,M.field_mean hm,div_self (M.degree_pos b).ne',one_mul]

theorem rank_one_update (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν) :
    M.updateLaw ht hm = M.updateLaw ht hn := by
  apply Visibility.Star.ext_law
  intro f
  apply (M.series ht hm f.continuous).sum.unique
  apply ((M.series ht hn f.continuous).sum).congr_fun
  intro k
  apply congrArg (pois t k * ·)
  cases k with
  | zero =>
    have hz : draws μ 0 = draws ν 0 := by
      unfold draws
      congr 1
      funext j
      exact Fin.elim0 j
    rw [hz]
  | succ k =>
    exact tensor_eq μ ν (M.test_cont _ f.continuous) fun i v =>
      (M.rank_one_single h t i v f hm).trans (M.rank_one_single h t i v f hn).symm

theorem rank_one_unique (ht : 0 ≤ t) (hm : M.Fixed t μ) (hn : M.Fixed t ν) : μ = ν :=
  (show μ = M.updateLaw ht hm.1 from ProbabilityMeasure.toMeasure_injective hm.2.symm).trans
    ((M.rank_one_update h ht hm.1 hn.1).trans (ProbabilityMeasure.toMeasure_injective hn.2))

end SBM
end Visibility
