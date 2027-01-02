module
public import Visibility.ClosedMerges
public import Visibility.HeldScore
public import Visibility.BatchLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout
namespace Net

theorem scaled_size {w : ℕ} (hw : 0 < w) :
    Tendsto (fun m : ℕ => w*m) atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact hm.trans (Nat.le_mul_of_pos_left m hw)

theorem expanded_size (w : ℕ) :
    Tendsto (fun m : ℕ => w*m + m) atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  omega

abbrev Adaptive (k m : ℕ) := Graph k → Fans k m → Mark (Fin k)

def promote {k m : ℕ} (H : Adaptive k m) : Score (k+m) := fun g =>
  Fin.append (fun i => ⟨(H (views k m g).1 (views k m g).2.1).val i,
    (by norm_num : (-1:ℝ) ≤ 0).trans ((H _ _).property i).1,((H _ _).property i).2⟩)
    (fun _ => ⟨0,by simp⟩)

end Net

namespace SBM
open Net
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {k m w : ℕ} [NeZero k] {s u d b t ε : ℝ}

def selectedMark (H : Adaptive k m) (z : Sample k L × Batch L k m) :=
  H z.1.2 (leaves z.2)

theorem promoted_corr (a i : L) (H : Adaptive k m) (z : Sample (k+m) L) :
    correlation (fun l => M.kernel a l - M.kernel i l) (promote H) z =
      (k:ℝ)/(↑(k+m:ℕ):ℝ) *
        |M.intensity (selectedMark H (observeSample z)) (observeSample z).1.1 a -
         M.intensity (selectedMark H (observeSample z)) (observeSample z).1.1 i| := by
  have hk := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  rw [intensity,intensity,← expect_sub]
  simp only [correlation,signedSum,promote,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    zero_mul,Finset.sum_const_zero,add_zero,expect_uniform,Fintype.card_fin,observeSample,
    selectedMark,rows_left,abs_div,Nat.abs_cast]
  unfold leaves
  simp_rw [← sub_mul, mul_comm (_ : ℝ) (M.kernel a _ - M.kernel i _)]
  field_simp

theorem adaptive_mean (hu : u/(↑(k+m:ℕ):ℝ) = s/k) (hkm : m ≤ k)
    (a i : L) (H : Adaptive k m) :
    (M.splitLaw s k m).expect (fun z =>
      |M.intensity (selectedMark H z) z.1.1 a - M.intensity (selectedMark H z) z.1.1 i|) ≤
      2 * M.gain u (fun l => M.kernel a l - M.kernel i l) (promote H) := by
  let G := fun z : Sample k L × Batch L k m =>
      |M.intensity (selectedMark H z) z.1.1 a - M.intensity (selectedMark H z) z.1.1 i|
  have h : (M.joint (k+m) u).expect (fun z => G (observeSample z)) =
      (M.splitLaw s k m).expect G := by
    rw [splitLaw,expect_bind]
    exact M.train_holdout hu (fun x y => G (x,y))
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have hp : (1:ℝ) ≤ 2*((k:ℝ)/(↑(k+m:ℕ):ℝ)) := by
    rw [← mul_div_assoc,one_le_div (by positivity)]
    exact_mod_cast (by omega : k+m ≤ 2*k)
  unfold gain
  rw [funext (M.promoted_corr a i H)]
  change (M.splitLaw s k m).expect G ≤ 2 * (M.joint (k+m) u).expect
    (fun z => (k:ℝ)/(↑(k+m:ℕ):ℝ) * G (observeSample z))
  rw [expect_mul_left,h,← mul_assoc]
  exact le_mul_of_one_le_left (expect_nonneg _ fun _ => abs_nonneg _) hp

theorem adaptive_spread (hd : 0 < d) (b : ℝ) (hu : 0 < u) (hut : u < t)
    (w : ℕ) (hw : 0 < w)
    (hr : ∀ k m : ℕ, 0 < m → k = w*m → u/(↑(k+m:ℕ):ℝ) = s/k) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (w*m)], ∀ M ∈ box L d b ∩ mergeSet π t,
      ∀ H : Adaptive (w*m) m, (M.splitLaw s (w*m) m).expect
        (fun z => M.markSpread π (selectedMark H z) z.1.1) ≤ ε := by
  let δ := ε/(2*(Fintype.card L+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he := eventually_all.mpr (fun a => merge_invisible π hd b hu hut
    (i := a) (point_eq π (π.val a)).symm hδ)
  filter_upwards [(expanded_size w).eventually he,eventually_gt_atTop (0:ℕ)] with m hm hm'
  intro inst M hM H
  unfold markSpread
  rw [expect_sum]
  have hl := Finset.sum_le_card_nsmul Finset.univ _ (2*δ) (fun a _ =>
    (M.adaptive_mean (hr (w*m) m hm' rfl) (Nat.le_mul_of_pos_left m hw)
      a (point π (π.val a)) H).trans
        (mul_le_mul_of_nonneg_left (hm a M hM (promote H)) (by norm_num)))
  rw [Finset.card_univ,nsmul_eq_mul] at hl
  have hx : δ*(2*(Fintype.card L+1)) = ε := div_mul_cancel₀ _ (by positivity)
  exact hl.trans (by linarith)

end SBM
end Visibility
