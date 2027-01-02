module
public import Visibility.Spatial

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Spatial
open scoped SBM
variable {L : Type*} [Fintype L] {M : SBM L}

structure Chain (M : SBM L) where
  low : M.Domain
  seed : M.Domain
  T : M.Domain → M.Domain
  mono : Monotone T
  cont : Continuous T
  init : low ≤ seed
  sub : low ≤ T low
  sup : T seed ≤ seed

namespace Chain
variable (C : Chain M) (w : ℕ)

def start (z : ℤ) := if z ≤ 0 then C.seed else C.low

def next (x : Line M) (z : ℤ) := if z ≤ 0 then C.seed else C.T (smooth M w x z)

def orbit (k : ℕ) := (C.next w)^[k] C.start

theorem zero : C.orbit w 0 = C.start := rfl

theorem succ (k : ℕ) : C.orbit w (k+1) = C.next w (C.orbit w k) :=
  Function.iterate_succ_apply' _ _ _

theorem next_mono : Monotone (C.next w) := by
  intro x y h z
  unfold next
  split
  · exact le_rfl
  · exact C.mono (smooth_mono M w h z)

theorem next_cont : Continuous (C.next w) := by
  apply continuous_pi
  intro z
  by_cases h : z ≤ 0
  · simp only [next,ite_eq_left h]; exact continuous_const
  · simp only [next,ite_eq_right h]
    exact C.cont.comp (smooth_cont M w z)

theorem grows : Monotone (C.orbit w) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero =>
    rw [succ,zero]
    intro z
    have h : (fun _ => C.low) ≤ C.start := fun i => by
      unfold start
      split
      · exact C.init
      · exact le_rfl
    have hh := smooth_mono M w h z
    rw [smooth_const] at hh
    unfold next
    by_cases hz : z ≤ 0
    · simp [start,hz]
    · rw [ite_eq_right hz,show C.start z = C.low by simp [start,hz]]
      exact C.sub.trans (C.mono hh)
  | succ k ih =>
    rw [C.succ w (k+1)]
    exact le_trans (by rw [C.succ w k] : C.orbit w (k+1) ≤ C.next w (C.orbit w k))
      (C.next_mono w ih)

theorem bounded (k : ℕ) : C.orbit w k ≤ fun _ => C.seed := by
  induction k with
  | zero =>
    intro z
    rw [zero,start]
    split
    · exact le_rfl
    · exact C.init
  | succ k ih =>
    intro z
    rw [succ,next]
    split
    · exact le_rfl
    · have hh := smooth_mono M w ih z
      rw [smooth_const] at hh
      exact (C.mono hh).trans C.sup

theorem spatial (k : ℕ) : Antitone (C.orbit w k) := by
  induction k with
  | zero =>
    intro i j hij
    simp only [zero,start]
    split <;> split
    all_goals first | exact le_rfl | exact C.init | omega
  | succ k ih =>
    intro i j hij
    by_cases hi : i ≤ 0
    · have h : C.orbit w (k+1) i = C.seed := by rw [succ,next,ite_eq_left hi]
      rw [h]
      exact C.bounded w _ j
    have hj : ¬ j ≤ 0 := by omega
    rw [succ,next,next,ite_eq_right hi,ite_eq_right hj]
    exact C.mono (smooth_anti M w ih hij)

def profile : Line M := (compact_increasing (C.grows w)).choose

theorem profile_limit : Tendsto (C.orbit w) atTop (𝓝 (C.profile w)) :=
  (compact_increasing (C.grows w)).choose_spec.1

theorem profile_at (i : ℤ) :
    Tendsto (fun k => C.orbit w k i) atTop (𝓝 (C.profile w i)) :=
  tendsto_pi_nhds.mp (C.profile_limit w) i

theorem profile_fixed : C.next w (C.profile w) = C.profile w := by
  have h := (C.next_cont w).continuousAt.tendsto.comp (C.profile_limit w)
  have h' := (C.profile_limit w).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,C.succ] at h h'
  exact tendsto_nhds_unique h h'

theorem profile_anti : Antitone (C.profile w) :=
  fun i j hij => le_of_tendsto_of_tendsto (C.profile_at w j) (C.profile_at w i)
    (Eventually.of_forall fun k => C.spatial w k hij)

theorem boundary {i : ℤ} (hi : i ≤ 0) : C.profile w i = C.seed := by
  have h := congrFun (C.profile_fixed w) i
  rwa [next,ite_eq_left hi,eq_comm] at h

theorem inside {i : ℤ} (hi : 0 < i) :
    C.T (smooth M w (C.profile w) i) = C.profile w i := by
  have h := congrFun (C.profile_fixed w) i
  rwa [next,ite_eq_right hi.not_ge] at h

theorem below_seed (z) : C.profile w z ≤ C.seed :=
  le_of_tendsto (C.profile_at w z) (Eventually.of_forall fun k => C.bounded w k z)

theorem above_low (z) : C.low ≤ C.profile w z := by
  have h := (compact_increasing (C.grows w)).choose_spec.2 0 z
  apply le_trans _ h
  rw [zero,start]
  split
  · exact C.init
  · exact le_rfl

def tail := (compact_decreasing (C.profile_anti w)).choose

theorem tail_limit : Tendsto (C.profile w) atTop (𝓝 (C.tail w)) :=
  (compact_decreasing (C.profile_anti w)).choose_spec.1

theorem tail_le (z) : C.tail w ≤ C.profile w z :=
  (compact_decreasing (C.profile_anti w)).choose_spec.2 z

theorem tail_bounds : C.low ≤ C.tail w ∧ C.tail w ≤ C.seed :=
  ⟨ge_of_tendsto (C.tail_limit w) (Eventually.of_forall (C.above_low w)),
    (C.tail_le w 0).trans (C.below_seed w _)⟩

theorem tail_fixed : C.T (C.tail w) = C.tail w := by
  have h := C.cont.continuousAt.tendsto.comp (smooth_lim M w (C.tail_limit w))
  apply tendsto_nhds_unique _ (C.tail_limit w)
  exact h.congr' ((eventually_gt_atTop (0:ℤ)).mono fun i hi => C.inside w hi)

theorem compare (D : Chain M) (hl : C.low ≤ D.low) (hs : C.seed ≤ D.seed)
    (ht : ∀ x, C.T x ≤ D.T x) : C.tail w ≤ D.tail w := by
  have h (k : ℕ) : C.orbit w k ≤ D.orbit w k := by
    induction k with
    | zero =>
      intro z
      simp only [zero,start]
      split <;> assumption
    | succ k ih =>
      rw [succ,succ]
      refine le_trans ?_ (D.next_mono w ih)
      intro z
      unfold next
      split
      · exact hs
      · exact ht _
  apply le_of_tendsto_of_tendsto (C.tail_limit w) (D.tail_limit w)
  exact Eventually.of_forall fun z => le_of_tendsto_of_tendsto (C.profile_at w z)
    (D.profile_at w z) (Eventually.of_forall fun k => h k z)

end Chain
end Spatial
end Visibility
