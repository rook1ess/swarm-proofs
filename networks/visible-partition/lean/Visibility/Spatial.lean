module
public import Visibility.Anchored

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

theorem compact_increasing {X ι : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [OrderClosedTopology X] [Preorder ι] [(atTop : Filter ι).NeBot] {f : ι → X} (hf : Monotone f) :
    ∃ x, Tendsto f atTop (𝓝 x) ∧ ∀ n, f n ≤ x := by
  let U := Ultrafilter.of (atTop : Filter ι)
  let x := (U.map f).lim
  have hx : Tendsto f (U : Filter ι) (𝓝 x) := (U.map f).le_nhds_lim
  have hu (n) : f n ≤ x := ge_of_tendsto hx ((Ultrafilter.of_le atTop)
    ((eventually_ge_atTop n).mono fun _ hn => hf hn))
  refine ⟨x,(tendsto_iff_ultrafilter _ _ _).2 ?_,hu⟩
  intro V hv
  let y := (V.map f).lim
  have hy : Tendsto f (V : Filter ι) (𝓝 y) := (V.map f).le_nhds_lim
  have hle : y ≤ x := le_of_tendsto hy (Eventually.of_forall hu)
  have hge : x ≤ y := le_of_tendsto hx (Eventually.of_forall fun n =>
    ge_of_tendsto hy (hv ((eventually_ge_atTop n).mono fun _ hn => hf hn)))
  rwa [le_antisymm hge hle]

theorem compact_decreasing {X ι : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [OrderClosedTopology X] [Preorder ι] [(atTop : Filter ι).NeBot] {f : ι → X} (hf : Antitone f) :
    ∃ x, Tendsto f atTop (𝓝 x) ∧ ∀ n, x ≤ f n := by
  let : CompactSpace (OrderDual X) := ‹CompactSpace X›
  let : OrderClosedTopology (OrderDual X) := ⟨isClosed_le continuous_snd continuous_fst (α := X)⟩
  exact compact_increasing (X := OrderDual X) (f := f) hf

namespace Spatial
open scoped SBM
abbrev Step (w : ℕ) := Option (Bool × Fin w)

def shift {w : ℕ} (i : Step w) : ℤ :=
  match i with
  | none => 0
  | some (true,j) => j.val + 1
  | some (false,j) => -(j.val + 1 : ℤ)

def block (w : ℕ) (z : ℤ) (f : ℤ → ℝ) :=
  f z + ∑ j ∈ Finset.range w, (f (z+(j+1:ℤ)) + f (z-(j+1:ℤ)))

theorem block_shift (w : ℕ) (z : ℤ) (f : ℤ → ℝ) :
    block w z f - block w (z+1) f = f (z-w) - f (z+w+1) := by
  induction w with
  | zero => simp [block]
  | succ w ih =>
    unfold block at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ,
      show z+1 - ((w:ℤ)+1) = z-w by omega,show z+((w:ℤ)+1) = z+w+1 by omega,
      show z+1+((w:ℤ)+1) = z+w+1+1 by omega]
    linarith

theorem block_steps (w : ℕ) (z : ℤ) (f : ℤ → ℝ) :
    (uniform (Step w)).expect (fun i => f (z + shift i)) = block w z f / (2*w+1:ℝ) := by
  rw [expect_uniform,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Step,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,shift,add_zero,← sub_eq_add_neg,block,
    Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (z+(j+1:ℤ))) w,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => f (z-(j+1:ℤ))) w]

variable {L : Type*} [Fintype L] (M : SBM L)

abbrev Line := ℤ → M.Domain

def smooth (w : ℕ) (x : Line M) (z : ℤ) :=
  M.pool (uniform (Step w)) (fun i => x (z + shift i))

theorem smooth_const (w : ℕ) (a : M.Domain) (z : ℤ) :
    smooth M w (fun _ => a) z = a := M.pool_const _ _

theorem smooth_mono (w : ℕ) {x y : Line M} (h : x ≤ y) : smooth M w x ≤ smooth M w y :=
  fun _ => M.pool_mono _ (fun _ => h _)

theorem smooth_anti (w : ℕ) {x : Line M} (h : Antitone x) : Antitone (smooth M w x) :=
  fun _ _ h' => M.pool_mono _ (fun _ => h (add_le_add_left h' _))

theorem smooth_cont (w : ℕ) (z : ℤ) : Continuous (fun x : Line M => smooth M w x z) :=
  (M.pool_cont _).comp (continuous_pi fun _ => continuous_apply _)

theorem smooth_lim (w : ℕ) {x : Line M} {a : M.Domain} (h : Tendsto x atTop (𝓝 a)) :
    Tendsto (smooth M w x) atTop (𝓝 a) := by
  have ht : Tendsto (fun z i => x (z + shift (w := w) i)) atTop (𝓝 (fun _ => a)) :=
    tendsto_pi_nhds.mpr fun i => h.comp (tendsto_atTop_add_const_right _ (shift i) tendsto_id)
  rw [← M.pool_const (uniform (Step w)) a]
  exact (M.pool_cont _).continuousAt.tendsto.comp ht

theorem pair_smooth (w : ℕ) (x : Line M) (a : M.Domain) (z : ℤ) :
    M.pair a (smooth M w x z) = block w z (fun i => M.pair a (x i)) / (2*w+1:ℝ) := by
  rw [smooth,M.pair_pool]
  exact block_steps _ _ (fun i => M.pair a (x i))

end Spatial
end Visibility
