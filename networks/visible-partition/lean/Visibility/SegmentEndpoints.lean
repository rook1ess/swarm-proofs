module
public import Visibility.SegmentPath

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Astra.Binary
namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M N : SBM L) (π : Grouping L C) {n : ℕ} {s t r d b : ℝ}

theorem first_start (h : M.prior = N.prior) (t r : ℝ) (n : ℕ) :
    obsLaw (M.iid n) (M.firstPath N t r n 0) (1/n) =
      obsLaw (N.iid n) (N.secondPath t r n 0) (1/n) := by
  have he : M.firstPath N t r n 0 = N.secondPath t r n 0 := by
    funext x e
    simp [firstPath,secondPath,segmentKernel,Model.weights]
  rw [he,Model.iid,Model.iid,h]

theorem first_end (t r : ℝ) (n : ℕ) :
    obsLaw (M.iid n) (M.firstPath N t r n 1) (1/n) = M.law n t := by
  have he : M.firstPath N t r n 1 = M.secondPath t r n 1 := by
    funext x e
    simp only [firstPath,secondPath,segmentKernel,Model.weights,one_mul]
    ring
  rw [he,M.second_obs,show schedule t r 1 = t by unfold schedule;ring]

theorem first_range (ht : 0 < t) (hr : t < r)
    (hw : ∀ a j, M.kernel a j ∈ Set.Icc d b)
    (hu : ∀ a j, N.kernel a j ∈ Set.Icc d b) (hd : 0 < d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (x : Labels n L) (i : Edge n) :
    M.firstPath N t r n s x i ∈ Set.Icc (t*d) (r*b+1) := by
  have hy := schedule_range hr hs
  have he := M.segment_range N hs (hw (x i.val.1) (x i.val.2)) (hu _ _)
  refine ⟨mul_le_mul hy.1 he.1 hd.le (ht.le.trans hy.1),?_⟩
  exact (mul_le_mul hy.2 he.2 (hd.le.trans he.1) (ht.le.trans hr.le)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem second_range (ht : 0 < t) (hr : t < r)
    (hu : ∀ a j, N.kernel a j ∈ Set.Icc d b) (hd : 0 < d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (x : Labels n L) (i : Edge n) :
    N.secondPath t r n s x i ∈ Set.Icc (t*d) (r*b+1) := by
  have hy := schedule_range hr hs
  have he := hu (x i.val.1) (x i.val.2)
  refine ⟨mul_le_mul hy.1 he.1 hd.le (ht.le.trans hy.1),?_⟩
  exact (mul_le_mul hy.2 he.2 (hd.le.trans he.1) (ht.le.trans hr.le)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem perturbation_range (ht : 0 < t) (hr : t < r)
    (hw : ∀ a j, M.kernel a j ∈ Set.Icc d b)
    (hu : ∀ a j, N.kernel a j ∈ Set.Icc d b) (hd : 0 < d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (x : Labels n L) (i : Edge n) :
    |M.perturbation N t r n s x i| ≤ r*b+1 := by
  have he := hw (x i.val.1) (x i.val.2)
  have hf := hu (x i.val.1) (x i.val.2)
  have hh : |M.difference N (x i.val.1) (x i.val.2)| ≤ b := by
    unfold difference
    exact abs_le.mpr ⟨by linarith [he.1,hf.2],by linarith [hf.1,he.2]⟩
  rw [perturbation,abs_mul,abs_of_pos (schedule_pos ht hr hs)]
  exact (mul_le_mul (schedule_range hr hs).2 hh (abs_nonneg _) (ht.trans hr).le).trans
    (le_add_of_nonneg_right zero_le_one)

theorem segment_compare (h : M.prior = N.prior) (ht : 0 < t) (hr : t < r)
    (hw : ∀ a j, M.kernel a j ∈ Set.Icc d b)
    (hu : ∀ a j, N.kernel a j ∈ Set.Icc d b) (hd : 0 < d)
    (hc : Small (1/(n:ℝ)) (r*b+1)) :
    ∃ s : ℝ, ∃ hs : s ∈ Set.Icc (0:ℝ) 1, s ∈ Set.Ioo (0:ℝ) 1 ∧
      Pin.KL (M.law n t) (N.law n t) ≤
      Drift.factor (speed t r s) (t*d) (r*b+1) *
        (2*(schedule t r s ^ 2 * (M.segment N hs).pairPower (schedule t r s) n (M.difference N))
          + 8*(r*b+1)^4*Fintype.card (Edge n)*(1/(n:ℝ))^2) := by
  obtain ⟨s,hs,he⟩ := Drift.compare (M.iid n) (N.iid n) (a := speed t r)
    (mul_pos ht hd) hc (fun _ => speed_pos ht hr)
    (fun _ => M.first_range N ht hr hw hu hd) (fun _ => N.second_range ht hr hu hd)
    (fun _ => M.perturbation_range N ht hr hw hu hd)
    (fun _ => M.first_deriv N ht hr) (fun _ => N.second_deriv ht hr)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have h' := Set.Ioo_subset_Icc_self hs
  have hz (P : FiniteLaw (Graph n)) : Pin.KL P P = 0 := by
    unfold Pin.KL expect
    apply Finset.sum_eq_zero
    intro g _
    by_cases h0 : P.weight g = 0
    · rw [h0,zero_mul]
    simp [h0]
  rw [first_start M N h,hz,sub_zero,first_end,second_obs,
    show schedule t r 1 = t by unfold schedule;ring,perturbation_cost M N h'] at he
  exact ⟨s,h',hs,he⟩

end SBM
end Visibility
