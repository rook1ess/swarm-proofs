module
public import Visibility.RawTables

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout Astra.Binary ScoreTest RecoveryFit
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {k m D l j : ℕ} [NeZero k] [NeZero m]
  {N K s b : ℝ}

theorem pair_deviation (hK : 0 < K) (hN : N = K*m) (hr : 1/N = s/k)
    (hs : 0 < s) (sm : Small (s/k) b) (hu : ∀ a i, M.kernel a i ≤ b) (hm : m ≤ k)
    (h : Mark (Fin k)) (x : Labels k L) (hl : l ≤ 2*D) (hj : j ≤ 2*D) :
    (M.freshGraph m s x).expect (fun z =>
      |(fromGraph N h (leaves z.1) z.2).pairs D l j -
        mixedMoment M.edgeWeight (M.posn D s h x) (M.posn D s h x) l j|) ≤
        (2*Real.sqrt (K*b)+(3*b+4*s^2*b^3))/Real.sqrt m := by
  have hb := sm.hpos
  let S := M.spokes m s x
  let μ := mixedMoment M.edgeWeight (M.posn D s h x) (M.posn D s h x) l j
  let G := fun v : Batch L k m => 2/(m:ℝ)^2 * oriented (M.interaction h D l j) v
  have he := pair_fluctuation (m := m) (M.freshLaw s x) _ hb.le (M.interaction_ok hu h hl hj)
  have ha := (M.pair_bias hs sm hu h x hl hj).trans (div_root (by positivity) hm)
  have hh : S.expect (fun v => |G v - μ|) ≤ (3*b+4*s^2*b^3)/Real.sqrt m := by
    rw [add_div]
    exact add_bias S he ha
  have hf (v : Batch L k m) :
      (M.fringe (s/k) (fun i => (v i).1)).expect (fun g =>
        |(fromGraph N h (leaves v) g).pairs D l j - μ|) ≤
      2*Real.sqrt (K*b)/Real.sqrt m + |G v - μ| :=
    add_bias _ (M.fringe_deviation hK hN hr sm hu h v hl hj) le_rfl
  rw [freshGraph,expect_bind,add_div]
  apply (S.expect_mono hf).trans
  rw [expect_add,expect_const]
  exact add_le_add le_rfl hh

end SBM
end Visibility
