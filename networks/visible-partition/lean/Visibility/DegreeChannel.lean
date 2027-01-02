module
public import Visibility.DegreeVariance
public import Visibility.Quotient

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Listing Real Function
variable {n : ℕ} {b : ℝ} {L : Type*} [Fintype L] {M : SBM L}

structure Window (M : SBM L) (b : ℝ) (n : ℕ) : Prop where
  pos : 0 < (n:ℝ)
  nonneg : 0 ≤ b
  large : b ≤ n
  upper : ∀ i j, M.kernel i j ≤ b

theorem Window.bounded (h : Window M b n) (i j : L) : |M.kernel i j| ≤ b :=
  (abs_of_pos (M.positive _ _)).trans_le (h.upper i j)

theorem Window.sparse (h : Window M b n) (x : Labels n L) : Sparse (M.rate 1 x) b := by
  refine ⟨h.pos,h.nonneg,h.large,fun e => ?_⟩
  rw [Model.rate,one_mul]
  exact ⟨div_nonneg (M.positive _ _).le h.pos.le,
    div_le_div_of_nonneg_right (h.upper _ _) h.pos.le⟩

theorem Window.degree_range (h : Window M b n) (i : L) : M.degree i ∈ Set.Icc (0:ℝ) b :=
  ⟨M.prior.expect_nonneg fun _ => (M.positive _ _).le,
    (M.prior.expect_mono (h.upper i)).trans_eq (M.prior.expect_const _)⟩

theorem intensity_eq (M : SBM L) (x : Labels n L) (i : Fin n) :
    intensity (M.rate 1 x) i = (∑ j ∈ Finset.univ.erase i, M.kernel (x i) (x j))/n := by
  simp only [intensity,Model.rate,one_mul,← Finset.sum_div]
  rw [star_sum i (fun i j => M.kernel (x i) (x j)) (fun _ _ => M.symmetric _ _)]

theorem Window.replaced (h : Window M b n) (i : Fin n) (x : Labels n L) (a : L) :
    |intensity (M.rate 1 (update x i a)) i - M.degree (update x i a i)| ≤
      (|∑ j, M.kernel a (x j) - n*M.degree a| + b)/n := by
  have hs : (∑ j ∈ Finset.univ.erase i, M.kernel a (update x i a j)) =
      (∑ j, M.kernel a (x j)) - M.kernel a (x i) := by
    rw [← Finset.sum_erase_add _ (fun j => M.kernel a (x j)) (Finset.mem_univ i),
      add_sub_cancel_right]
    exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
  have hh (v : ℝ) : v/n-M.degree a = (v-M.degree a*n)/n := by
    rw [sub_div,mul_div_cancel_right₀ _ h.pos.ne']
  rw [intensity_eq,update_self,hs,hh,abs_div,abs_of_pos h.pos]
  apply div_le_div_of_nonneg_right _ h.pos.le
  rw [sub_right_comm,mul_comm (M.degree a)]
  exact (abs_sub _ _).trans (add_le_add le_rfl (h.bounded _ _))

theorem Window.intensity_error (h : Window M b n) (i : Fin n) :
    (M.iid n).expect (fun x => |intensity (M.rate 1 x) i - M.degree (x i)|) ≤
      (2*b*sqrt n+b)/n := by
  rw [Model.iid,← average_invariant (fun _ : Fin n => M.prior) i]
  unfold average
  rw [swap_expect _ _ (fun x a => |intensity (M.rate 1 (update x i a)) i -
    M.degree (update x i a i)|)]
  apply le_trans _ (M.prior.expect_const _).le
  apply expect_mono
  intro a
  apply (expect_mono _ fun x => h.replaced i x a).trans
  rw [expect_div,expect_add,expect_const]
  exact div_le_div_of_nonneg_right (add_le_add
    (mean_error M.prior (M.kernel a) h.nonneg (h.bounded a) n) le_rfl) h.pos.le

end DegreeTest
end Visibility
