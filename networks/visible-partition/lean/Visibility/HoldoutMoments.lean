module
public import Visibility.ClassResponse

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout ScoreTest Astra.Binary

namespace Holdout
variable {C L : Type*} [Fintype C] {k m : ℕ} [NeZero m]

abbrev Batch (L : Type*) (k m : ℕ) := Fin m → L × Obs (Fin k)

def signed (h : Mark (Fin k)) (f : L → ℝ) (v : Batch L k m) (i : Orders C) :=
  (uniform (Fin m)).expect fun j => f (v j).1 * pgf h (level i) (v j).2

def observed (h : Mark (Fin k)) (v : Fans k m) (i : Orders C) :=
  (uniform (Fin m)).expect fun j => pgf h (level i) (v j)

theorem observation (h : Mark (Fin k)) (v : Batch L k m) :
    signed (C := C) h (fun _ => 1) v = observed h (fun j => (v j).2) := by
  funext i
  simp only [signed,observed,one_mul]

end Holdout

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C] (M : SBM L)
    (π : Grouping L C) {k m : ℕ} [NeZero k] [NeZero m] {s b : ℝ}

def target (f : L → ℝ) (s : ℝ) (h : Mark (Fin k)) (x : Labels k L) :=
  profile (fun c => M.classMean π c f) (M.locations π s h x)

theorem target_one (s : ℝ) (h : Mark (Fin k)) (x : Labels k L) :
    M.target π (fun _ => 1) s h x = profile (M.coarsePrior π).weight (M.locations π s h x) := by
  simp [target,classMean,coarsePrior]

theorem order_fluctuation (hs : 0 < s) (sm : Small (s/k) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (f : L → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B)
    (h : Mark (Fin k)) (x : Labels k L) (i : Orders C) :
    (M.spokes m s x).expect (fun v => |signed h f v i - M.target π f s h x i|) ≤
      2*B/Real.sqrt m + B * (2*s^2*b^2/k + s*M.markSpread π h x) := by
  let F := fun z : L × Obs (Fin k) => f z.1 * pgf h (level i) z.2
  have hF (z) : |F z| ≤ B := by
    have hp := pgf_interval h (level_interval i) z.2
    unfold F
    rw [abs_mul,abs_of_nonneg hp.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp.2).trans (hf _)
  let a := (M.freshLaw s x).expect F
  apply (expect_mono _ (fun v => abs_sub_le (signed h f v i) a (M.target π f s h x i))).trans
  rw [expect_add,expect_const]
  exact add_le_add (iid_fluctuation (n := m) (M.freshLaw s x) F hB hF)
    (M.mean_response π hs sm hu h x i f hf)

theorem batch_error (hs : 0 < s) (sm : Small (s/k) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (f : L → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B)
    (h : Mark (Fin k)) (x : Labels k L) :
    (M.spokes m s x).expect (fun v => discrepancy (signed h f v) (M.target π f s h x)) ≤
      Fintype.card (Orders C) * (2*B/Real.sqrt m + B * (2*s^2*b^2/k + s*M.markSpread π h x)) := by
  unfold discrepancy
  rw [expect_sum]
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ =>
    M.order_fluctuation π hs sm hu f hB hf h x i)).trans_eq
  rw [Finset.card_univ,nsmul_eq_mul]

end SBM
end Visibility
