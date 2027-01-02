module
public import Visibility.RestrictedDependence

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

omit [Fintype L] [NeZero n] in
theorem unit_label (i : Fin n) (a : L) (x : Labels n L) :
    indic (labelsAt n i) a x ∈ Set.Icc (0:ℝ) 1 := by
  unfold indic; split <;> simp

theorem couple_sum (P : FiniteLaw (Labels (n+1) L)) :
    (uniform (Fin n)).expect (fun i => (uniform (Fin n)).expect fun j =>
      ∑ b, ∑ a, condition (W.atLabel 0).kernel
        (couple (indic (labelsAt n i) a) (indic (labelsAt n j) b)) P) =
    condition (W.atLabel 0).kernel reduced P := by
  unfold condition
  simp only [← expect_fintype_sum]
  have h (i : Fin n) :
      (uniform (Fin n)).expect (fun j => (W.markDist P).expect fun y =>
        ∑ b, ∑ a, couple (indic (labelsAt n i) a) (indic (labelsAt n j) b) (W.markedPost P y)) =
      (W.markDist P).expect (fun y => (uniform (Fin n)).expect fun j =>
        ∑ b, ∑ a, couple (indic (labelsAt n i) a) (indic (labelsAt n j) b) (W.markedPost P y)) :=
    swap_expect _ _ _
  unfold markDist markedPost at h
  simp_rw [h]
  rw [swap_expect]
  rfl

theorem burden_transfer (sm : Small (t/n) b) (ht : 0 ≤ t) (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a)
    (Q : FiniteLaw (Labels n L)) :
    (ρ*exp (-(t*b)))^2*burden Q ≤
      16*(ρ*exp (-(t*b)))*exp t * W.receive M t burden Q +
      109*(Fintype.card L:ℝ)^2*isolationCost M t Q := by
  have hs := expect_mono (uniform (Fin n)) fun i => expect_mono (uniform (Fin n)) fun j =>
    Finset.sum_le_sum (s := Finset.univ) fun v _ => Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      W.isolated_couple M sm ht hd hp hw hρ Q (unit_label i u) (unit_label j v)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,expect_mul_left,expect_add,expect_const,
    W.couple_sum] at hs
  have he := mul_le_mul_of_nonneg_left (W.isolated_dep M sm (fun a i => (hw a i).2) Q)
    (show 0 ≤ 4*(ρ*exp (-(t*b))) by positivity)
  apply hs.trans
  linarith only [he]

end Side
end Visibility
