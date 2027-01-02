module
public import Visibility.Smoothing

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] {Y Z : Type} [Fintype Y] [Fintype Z]
    (W : Side L Y) (U : Side L Z) (M : SBM L) {t b η ε : ℝ}
    {n : ℕ} [NeZero n] (m r : ℕ) [NeZero m] [NeZero r]
    (sm : Small (t/n) b) (se : Small η b) (hu : ∀ a i, M.kernel a i ≤ b)
    (v : Msg L)

include hu in
theorem probe_walk :
    (uniform (Fin r)).expect (fun k => M.probe (W.means U M t m n (k.val+1)) v -
      M.probe (W.means U M t m n k.val) v) ≤ (b+1)^2/r :=
  telescope_avg (fun i => M.probe (W.means U M t m n i) v) (fun _ => M.probe_range hu _ _) r

include sm in
theorem smooth_bit (hc : U.Contains (bit M se hu v)) :
    (W.append (bit M se hu v)).smooth U M t m n r - W.smooth U M t m n r ≤
      η * (M.probe (W.smoothedLaw U M t m n r) v + (b+1)^2/r + 2*η*(b+1)^2) := by
  let V := bit M se hu v
  let g := fun k => M.probe (W.means U M t m n k) v
  have h (k : Fin r) :
      ((W.append V).rounds U k.val).density M t m n - (W.rounds U k.val).density M t m n ≤
        η*g (k.val+1) + 2*η^2*(b+1)^2 := by
    rw [(W.through U V k.val).density_eq M t m n]
    apply ((W.rounds U k.val).bit_bracket M m sm se hu v).2.trans
    exact add_le_add (mul_le_mul_of_nonneg_left
      (M.probe_mono ((W.rounds U k.val).contains_mono U V M t m n hc) v) se.pos.le) le_rfl
  have hl : (uniform (Fin r)).expect (fun k => g (k.val+1)) -
      M.probe (W.smoothedLaw U M t m n r) v ≤ (b+1)^2/r := by
    rw [smooth_probe,← expect_sub]
    exact W.probe_walk U M m r hu v
  rw [smooth,smooth,← expect_sub]
  apply (expect_mono _ h).trans
  rw [expect_add,expect_const,expect_mul_left]
  linarith [mul_le_mul_of_nonneg_left hl se.pos.le]

def avgFluct (t : ℝ) (m n r : ℕ) [NeZero m] [NeZero n] [NeZero r] (v : Msg L) :=
  (uniform (Fin r)).expect (fun k => (W.rounds U k.val).fluctuation M t m n v)

include sm in
theorem fluctuation_walk (hc : U.Contains (bit M se hu v))
    (he : ∀ k : Fin r, (W.rounds U k.val).columnDev (bit M se hu v) M t m n ≤ n*(η*ε)) :
    W.avgFluct U M t m n r v ≤ 2*(ε + (b+1)^2/r + 2*η*(b+1)^2) := by
  let V := bit M se hu v
  let g := fun k => M.probe (W.means U M t m n k) v
  have h (k : Fin r) : (W.rounds U k.val).fluctuation M t m n v ≤
      2*(ε+(g (k.val+1)-g k.val)+2*η*(b+1)^2) := by
    apply ((W.rounds U k.val).probe_fluctuation M sm se hu v (he k)).trans
    have hh : M.probe (((W.rounds U k.val).append V).meanLaw M t m n) v ≤ g (k.val+1) :=
      M.probe_mono ((W.rounds U k.val).contains_mono U V M t m n hc) v
    unfold V g means at *
    linarith
  apply (expect_mono _ h).trans
  rw [expect_mul_left,expect_add,expect_const,expect_add,expect_const]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (W.probe_walk U M m r hu v)) le_rfl) (by norm_num)

end Side
end Visibility
