module
public import Visibility.Birth

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open MeasureTheory Visibility.Star Real Astra.Binary
variable {L : Type*} [Fintype L] {n : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

theorem exact_birth (sm : Small (t/n) b) (hu : ∀ a c, M.kernel a c ≤ b)
    (Q : FiniteLaw (Labels n L)) (f : Obs (Fin n) → ℝ) :
    HasSum (fun k => pois t k * (positions n k).expect
      (fun z => M.listMass t Q z * f (neighbors z))) ((M.birth t Q).expect f) := by
  have hs (a : L) : HasSum (fun k => pois t k * (positions n k).expect
      (fun z => M.listed t a Q z * f (neighbors z)))
      (M.prior.weight a * (M.fanGiven t Q a).expect f) := by
    rw [fanGiven,output_expect,← expect_mul_left]
    have he := expect_series Q (f := fun k x => pois t k * (positions n k).expect
        (fun z => M.listWeight t a x z * f (neighbors z)))
      (g := fun x => M.prior.weight a * (M.fan t a x).expect f)
      (fun x => M.exact_star sm hu a x f)
    convert he using 1
    funext k
    rw [expect_mul_left,swap_expect]
    simp only [listed,expect_mul_right]
  rw [birth,output_expect,expect]
  convert (hasSum_sum (s := Finset.univ) fun a _ => hs a) using 1
  funext k
  simp only [listMass,Finset.sum_mul,expect_fintype_sum,Finset.mul_sum]

def bpValue (t : ℝ) (μ : Law L) (f : C(Msg L,ℝ)) :=
  ∑' k, pois t k * ∫ v, M.test t f v ∂draws μ k

theorem bpValue_sum (ht : 0 ≤ t) (μ : Law L) (f : C(Msg L,ℝ)) :
    HasSum (fun k => pois t k * ∫ v, M.test t f v ∂draws μ k) (M.bpValue t μ f) := by
  obtain ⟨b,_,hb⟩ := M.bound
  apply Summable.hasSum
  apply Summable.of_norm_bounded (((pois_geom t b).mul_left (exp t)).mul_right ‖f‖)
  intro k
  rw [norm_mul,Real.norm_of_nonneg (pois_nonneg ht k)]
  apply (mul_le_mul_of_nonneg_left (M.test_bound hb ht μ f k) (pois_nonneg ht k)).trans_eq
  ring

theorem bpValue_eq (ht : 0 ≤ t) {μ : Law L} (hm : M.HasPrior μ) (f : C(Msg L,ℝ)) :
    M.bpValue t μ f = ∫ u, f u ∂M.BP t μ :=
  (M.series ht hm f.continuous).sum.tsum_eq

end SBM
end Visibility
