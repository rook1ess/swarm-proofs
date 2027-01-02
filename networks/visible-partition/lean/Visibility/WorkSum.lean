module
public import Visibility.LowerTail

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Spatial
open scoped SBM
variable {L : Type*} [Fintype L] {M : SBM L} {t : ℝ}

namespace Chain
variable (C : Chain M) (w : ℕ)

def gain (i j : ℤ) (k : ℕ) :=
  M.pair (C.orbit w (k+1) i) (C.orbit w (k+1) j) -
    M.pair (C.orbit w (k+1) i) (C.orbit w k j)

def partialGain (i j : ℤ) (n : ℕ) := ∑ k ∈ Finset.range n, C.gain w i j k

theorem gain_nonneg (i j : ℤ) (k : ℕ) : 0 ≤ C.gain w i j k :=
  sub_nonneg.mpr (M.pair_mono' _ (C.grows w (Nat.le_succ k) j))

theorem partial_mono (i j : ℤ) : Monotone (C.partialGain w i j) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [partialGain,partialGain,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (C.gain_nonneg w _ _ _)

theorem partial_le (i j : ℤ) (n : ℕ) : C.partialGain w i j n ≤ M.spread := by
  have hm (k : ℕ) : C.gain w i j k ≤
      M.pair M.top (C.orbit w (k+1) j) - M.pair M.top (C.orbit w k j) :=
    M.pair_mixed (M.le_full _) (C.grows w (Nat.le_succ k) j)
  apply (Finset.sum_le_sum (s := Finset.range n) fun k _ => hm k).trans
  rw [Finset.sum_range_sub (fun k => M.pair M.top (C.orbit w k j))]
  exact sub_le_sub (M.pair_upper _ _) (M.pair_lower _ _)

def totalGain (i j : ℤ) := ⨆ n, C.partialGain w i j n

theorem gain_limit (i j : ℤ) :
    Tendsto (C.partialGain w i j) atTop (𝓝 (C.totalGain w i j)) :=
  tendsto_atTop_ciSup (C.partial_mono w i j)
    ⟨M.spread,by rintro _ ⟨n,rfl⟩; exact C.partial_le w i j n⟩

theorem gain_pos (i j : ℤ) : 0 ≤ C.totalGain w i j :=
  ge_of_tendsto (C.gain_limit w i j) (Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => C.gain_nonneg w _ _ _)

theorem gain_dual (i j : ℤ) :
    M.pair (C.profile w i) (C.profile w j) - M.pair (C.start i) (C.start j) ≤
      C.totalGain w i j + C.totalGain w j i := by
  have hh (k : ℕ) :
      M.pair (C.orbit w (k+1) i) (C.orbit w (k+1) j) -
      M.pair (C.orbit w k i) (C.orbit w k j) ≤ C.gain w i j k + C.gain w j i k := by
    have hx := M.pair_mixed (C.grows w (Nat.le_succ k) i) (C.grows w (Nat.le_succ k) j)
    unfold gain
    rw [M.pair_comm (C.orbit w (k+1) j) (C.orbit w (k+1) i),
      M.pair_comm (C.orbit w (k+1) j) (C.orbit w k i)]
    linarith
  have hl : Tendsto (fun k => M.pair (C.orbit w k i) (C.orbit w k j)) atTop
      (𝓝 (M.pair (C.profile w i) (C.profile w j))) :=
    M.pair_cont.continuousAt.tendsto.comp ((C.profile_at w i).prodMk_nhds (C.profile_at w j))
  apply le_of_tendsto_of_tendsto (hl.sub_const _) ((C.gain_limit w i j).add (C.gain_limit w j i))
  refine Eventually.of_forall fun n => ?_
  have hh' := Finset.sum_le_sum (s := Finset.range n) fun k _ => hh k
  rw [Finset.sum_range_sub (fun k => M.pair (C.orbit w k i) (C.orbit w k j)),
    Finset.sum_add_distrib] at hh'
  exact hh'

theorem gain_inner {i j : ℤ} (hi : 0 < i) (hj : 0 < j) :
    M.pair (C.tail w) (C.tail w) - M.pair C.low C.low ≤
      C.totalGain w i j + C.totalGain w j i := by
  apply le_trans _ (C.gain_dual w _ _)
  rw [start,start,ite_eq_right hi.not_ge,ite_eq_right hj.not_ge]
  exact sub_le_sub
    ((M.pair_mono (C.tail_le w i) _).trans (M.pair_mono' _ (C.tail_le w j))) le_rfl

end Chain
end Spatial
end Visibility
