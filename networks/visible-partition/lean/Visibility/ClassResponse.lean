module
public import Visibility.AtomLocation
public import Visibility.StarGenerating
public import Visibility.MarkTransfer

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open ScoreTest Holdout Astra.Binary

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] (M : SBM L)
    (π : Grouping L C) {k : ℕ} [NeZero k] {s b δ : ℝ}

def locations (s : ℝ) (h : Mark (Fin k)) (x : Labels k L) :=
  nodes s (fun i => M.intensity h x (point π i))

theorem intensity_nonneg (h : Mark (Fin k)) (x : Labels k L) (a : L) :
    0 ≤ M.intensity h x a :=
  expect_nonneg _ fun i => mul_nonneg (M.positive _ _).le (h.property i).1

theorem intensity_le (hu : ∀ a i, M.kernel a i ≤ b) (h : Mark (Fin k)) (x : Labels k L) (a : L) :
    M.intensity h x a ≤ b :=
  (expect_mono _ (g := fun _ => b) (fun i => (mul_le_of_le_one_right
    (M.positive _ _).le (h.property i).2).trans (hu a (x i)))).trans_eq (expect_const _ _)

theorem locations_cube (hs : 0 < s) (h : Mark (Fin k)) (x : Labels k L) :
    M.locations π s h x ∈ cube C := nodes_mem hs fun _ => M.intensity_nonneg _ _ _

theorem locations_spaced (hu : ∀ a i, M.kernel a i ≤ b)
    {h : Mark (Fin k)} {x : Labels k L} (he : M.Separated π δ h x) :
    M.locations π s h x ∈ spaced C s b δ := by
  refine ⟨fun i => M.intensity h x (point π i),⟨⟨fun _ => M.intensity_nonneg _ _ _,
    fun _ => M.intensity_le hu _ _ _⟩,fun a i hai => ?_⟩,rfl⟩
  exact he (point π a,point π i) (by simpa [cross,point_eq] using hai)

theorem fan_response (hs : 0 < s) (sm : Small (s/k) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (h : Mark (Fin k)) (x : Labels k L) (a : L) (i : Orders C) :
    |(M.fan s a x).expect (pgf h (level i)) - (M.locations π s h x (π.val a))^i.val| ≤
      2*s^2*b^2/k + s*M.markSpread π h x := by
  rw [locations,nodes_pow]
  have hl := level_interval i
  apply (abs_sub_le _ _ _).trans (add_le_add (M.star_pgf sm hu h hl a x) _)
  have hn (a) : -(level i*s*M.intensity h x a) ≤ 0 := neg_nonpos.mpr
    (mul_nonneg (mul_nonneg hl.1 hs.le) (M.intensity_nonneg _ _ _))
  apply (exp_lip_below (hn a) (hn (point π (π.val a)))).trans
  rw [Real.exp_zero,one_mul,neg_sub_neg,abs_sub_comm,← mul_sub,abs_mul,
    abs_of_nonneg (mul_nonneg hl.1 hs.le)]
  exact mul_le_mul (mul_le_of_le_one_left hs.le hl.2) (M.markSpread_bound π h x a)
    (abs_nonneg _) hs.le

variable [DecidableEq C]

theorem mean_response (hs : 0 < s) (sm : Small (s/k) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (h : Mark (Fin k)) (x : Labels k L) (i : Orders C) (f : L → ℝ)
    {B : ℝ} (hf : ∀ a, |f a| ≤ B) :
    |(M.freshLaw s x).expect (fun z => f z.1 * pgf h (level i) z.2) -
      profile (fun c => M.classMean π c f) (M.locations π s h x) i| ≤
      B * (2*s^2*b^2/k + s*M.markSpread π h x) := by
  let g := fun c => (M.locations π s h x c)^i.val
  have he : profile (fun c => M.classMean π c f) (M.locations π s h x) i =
      M.prior.expect (fun a => f a * g (π.val a)) := by
    rw [profile,moment,← M.sum_classes π f g]
    simp only [expect,mul_assoc,g]
  rw [he,freshLaw,expect_bind,← expect_sub]
  apply abs_expect_le
  intro a
  dsimp only
  rw [expect_mul_left,← mul_sub,abs_mul]
  have hB := (abs_nonneg _).trans (hf a)
  exact mul_le_mul (hf _) (M.fan_response π hs sm hu h x a i) (abs_nonneg _) hB

end SBM
end Visibility
