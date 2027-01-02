module
public import Visibility.FieldContact

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open MeasureTheory Pin Astra.Binary
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L)
    {t d b : ℝ} {n m : ℕ}

theorem cost_centre : W.cost M.centre = W.info M.prior := (W.cost_output M.prior).symm

theorem budget {μ : Law L} (hm : M.HasPrior μ) :
    W.average μ ≤ W.cost M.centre + Fintype.card L := by
  let g := fun a => Pin.KL (W.kernel a) W.base
  have hl (u : Msg L) : W.cost u ≤ linearTest g u := by
    let p : FiniteLaw L := ⟨u.val,u.property.1,u.property.2⟩
    rw [← W.coord_info u]
    exact (W.upper_true p).trans_eq (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  apply (integral_mono (compact_int W.cost_cont) (compact_int (linear_cont g)) hl).trans
  rw [M.linear_mean hm,W.cost_centre]
  have he : linearTest g M.centre = M.prior.expect g :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [he]
  exact sub_le_iff_le_add'.mp (W.info_gap M.prior).2

theorem potential_le (ht : 0 ≤ t) (x : M.Domain) :
    W.potential M t x.val ≤ M.potential t x.val + W.cost M.centre + Fintype.card L := by
  rw [potential,psi_formula _ M ht,SBM.potential]
  have h := W.budget M (M.bp_prior ht x.property)
  unfold average at h
  linarith

theorem column_iid (i : Fin n) : (W.atLabel i).info (M.iid n) = W.cost M.centre := by
  have he : (M.iid n).output (W.atLabel i).kernel = M.prior.output W.kernel := by
    apply weights_ext
    intro y
    exact iid_mean M.prior (fun a => (W.kernel a).weight y) i
  rw [W.cost_centre,info,price,he]
  rfl

theorem column_iid_lower (n : ℕ) :
    n*W.cost M.centre ≤ (W.column n).info (M.iid n) := by
  apply le_trans _ (tensor_lower (M.iid n) (fun i => W.atLabel i))
  simp [column_iid]

variable [DecidableEq L] [NeZero n]

theorem density_base (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (hm : 0 < m) : W.cost M.centre ≤ W.density M t m n := by
  let A := W.data M sm hu
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  apply le_of_mul_le_mul_left _ hp
  rw [W.price_eq M sm hu]
  have he : (W.column n).info (M.iid n) ≤ A.info (M.iid n) := by
    unfold A data
    rw [append_info]
    exact le_add_of_nonneg_right (expect_nonneg _ fun _ => info_pos _ _)
  exact (W.column_iid_lower M n).trans (he.trans (sub_nonneg.mp
    (Pin.cost A.kernel A.base (M.iid n) (uniform (Fin n)) (SBM.labelsAt n)
      A.positive A.full hm).1))

variable {Z : Type} [Fintype Z]

theorem density_mono (U : Side L Z) (sm : Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (m : ℕ) :
    W.density M t m n ≤ (W.append U).density M t m n := by
  apply sub_nonneg.mp
  rw [density_increment W U M m sm hu]
  apply div_nonneg _ (Nat.cast_nonneg _)
  rw [observe_eq W M sm hu]
  have hz : sample (uniform (Fin n)) (SBM.labelsAt n) (M.iid n) (W.data M sm hu).kernel m
      (fun _ => 0) = 0 := by simp [sample,condition,randomPins,step_const]
  exact hz.symm.le.trans (sample_mono _ _ _ _ _ fun Q => (U.column n).info_pos Q)

end Side
end Visibility
