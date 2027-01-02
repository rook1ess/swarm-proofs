module
public import Visibility.GraphConsequences
public import Visibility.MarkPrediction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C] (M : SBM L)
    (π : Grouping L C) {s ε : ℝ} {n : ℕ} [NeZero n]

theorem uniform_invisible {f : L → ℝ} (h : M.Invisible s f) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ X : Score n, M.gain s f X ≤ ε := by
  classical
  let bad (n) := ∃ X : Score n, ε < M.gain s f X
  let X : Algorithm := fun n => if he : bad n then Classical.choose he else
    fun _ _ => ⟨0,by simp⟩
  filter_upwards [(h X).eventually_lt_const hε] with n hn x
  by_contra! hh
  have he : bad n := ⟨x,hh⟩
  rw [show X n = Classical.choose he from dite_eq_left he] at hn
  exact hn.not_ge (Classical.choose_spec he).le

def markScore (H : Graph n → Mark (Fin n)) : Score n := fun g i =>
  ⟨(H g).val i,(by norm_num : (-1:ℝ) ≤ 0).trans ((H g).property i).1,((H g).property i).2⟩

theorem difference_score (a b : L) (H : Graph n → Mark (Fin n)) (z : Sample n L) :
    |M.intensity (H z.2) z.1 a - M.intensity (H z.2) z.1 b| =
      correlation (fun l => M.kernel a l - M.kernel b l) (markScore H) z := by
  rw [intensity,intensity,← expect_sub,expect_uniform,Fintype.card_fin,correlation,signedSum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by simp only [markScore]; ring

theorem intensity_close (hs : 0 < s) (hc : M.Classes π (M.rightLaw s).val)
    {a b : L} (he : π.val a = π.val b) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k], ∀ H : Graph k → Mark (Fin k),
      (M.joint k s).expect (fun z =>
        |M.intensity (H z.2) z.1 a - M.intensity (H z.2) z.1 b|) ≤ ε := by
  let f := fun l => M.kernel a l - M.kernel b l
  have hn : ¬ M.Signal π f := by
    rintro ⟨i,h⟩
    apply h
    simp only [classMean,f,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (M.classes_equitable π hs (M.right_max hs).1 hc _ _ he i)
  filter_upwards [M.uniform_invisible (M.current_invisible π f hs hc hn) hε] with k hk
  intro _ H
  simp_rw [difference_score]
  exact hk _

def point (π : Grouping L C) := Function.surjInv π.property

omit [Fintype L] [Fintype C] [DecidableEq C] in
theorem point_eq (c : C) : π.val (point π c) = c := Function.surjInv_eq π.property _

def markSpread (h : Mark (Fin n)) (x : Labels n L) :=
  ∑ a, |M.intensity h x a - M.intensity h x (point π (π.val a))|

omit [Fintype C] [DecidableEq C] in
theorem markSpread_nonneg (h : Mark (Fin n)) (x : Labels n L) : 0 ≤ M.markSpread π h x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [Fintype C] [DecidableEq C] in
theorem markSpread_bound (h : Mark (Fin n)) (x : Labels n L) (a : L) :
    |M.intensity h x a - M.intensity h x (point π (π.val a))| ≤ M.markSpread π h x :=
  Finset.single_le_sum (f := fun i => |M.intensity h x i -
    M.intensity h x (point π (π.val i))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

theorem markSpread_small (hs : 0 < s) (hc : M.Classes π (M.rightLaw s).val) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k], ∀ H : Graph k → Mark (Fin k),
      (M.joint k s).expect (fun z => M.markSpread π (H z.2) z.1) ≤ ε := by
  have : Nonempty L := M.inhabited
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := L))
  let δ := ε/Fintype.card L
  have he := eventually_all.mpr (fun a => M.intensity_close π hs hc
    (a := a) (point_eq π (π.val a)).symm (show 0 < δ from div_pos hε hp))
  filter_upwards [he] with k hk
  intro _ H
  unfold markSpread
  rw [expect_sum]
  apply (Finset.sum_le_card_nsmul _ _ δ (fun a _ => hk a H)).trans
  simp only [Finset.card_univ,nsmul_eq_mul,δ,mul_div_cancel₀ _ hp.ne',le_refl]

end SBM
end Visibility
