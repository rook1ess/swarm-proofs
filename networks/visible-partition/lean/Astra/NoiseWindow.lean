module

public import Astra.NoiseSteps

@[expose] public section
noncomputable section
namespace Astra

open FiniteLaw Binary Direction

namespace Signal
variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]
    (B : Signal X Y) (R : Signal X Z) (A : Signal X V) (p : FiniteLaw X)

theorem after_swap (F : FiniteLaw X → ℝ) :
    p.after ((B.both R).both A).send F = p.after ((B.both A).both R).send F := by
  simp only [after_both]
  exact expect_congr _ fun y => (p.posterior B.send y).after_comm R.send A.send F

theorem cost_swap :
    ((B.both R).both A).cost p = ((B.both A).both R).cost p := by
  simp only [cost_both,after_both,add_assoc]
  unfold after
  rw [← expect_add,← expect_add]
  congr 1
  apply expect_congr
  intro y
  have h := R.cost_both_comm A (p.posterior B.send y)
  rw [cost_both,cost_both] at h
  exact h

omit [Fintype X] in
theorem stable_mono {L : Type*} {n : ℕ} {B : Signal (Labels n L) Y} {v d v' d' : ℝ}
    (hb : B.Stable v d) (hv : v ≤ v') (hd : d ≤ d') : B.Stable v' d' :=
  ⟨fun f h x => (hb.noise f h x).trans hv,fun f h x i a b => (hb.truth f h x i a b).trans hd⟩

end Signal

namespace Sym
variable {L V : Type*} [Fintype L] [Fintype V] [DecidableEq L] [Nontrivial L]
    (S : Sym L) {n : ℕ} [NeZero n] (B : Signal (Labels n L) V)
    {t : ℝ} (s : Small (t/n) S.upper) {v d : ℝ}

def padded (j : ℕ) := B.both ((noisy S n).copies j)

theorem pad_stable (hb : B.Stable v d) {j m : ℕ} (hj : j ≤ m) :
    (S.padded B j).Stable (v + m*(2*S.width)^2) (d + m*(2*S.width/n)) := by
  have h : (noisy S n).Stable ((2*S.width)^2) (2*S.width/n) :=
    (noisyLabel L).mark_stable S
  have hp := S.width_pos
  exact Signal.stable_mono (B.stable_both _ hb ((noisy S n).stable_copies h j))
    (by gcongr) (by gcongr)

def noiseSlope (j : ℕ) := (S.data B s).future (S.model.iid n) (noisy S n) j

theorem noise_increasing : Monotone (S.noiseSlope B s) := Signal.future_inc _ _ _

theorem noise_bounds (j : ℕ) : S.noiseSlope B s j ∈ Set.Icc 0 (4*S.upper^2) :=
  (S.data B s).future_bound _ _ S.upper_ge (S.noisy_bound (n := n)) j

theorem noise_gain (j k : ℕ) :
    S.gainNoise (S.data (S.padded B j) s) k =
      S.noiseSlope B s (j+k) - S.noiseSlope B s j := by
  rw [gainNoise,noiseSlope,noiseSlope,Signal.future_add]
  unfold Signal.future
  rw [Signal.after_both (S.data (S.padded B j) s),Signal.after_both ((S.data B s).both _)]
  unfold data padded
  rw [Signal.after_swap B ((noisy S n).copies j) (S.graphSignal s) _ (fun r => _),
    Signal.after_swap B ((noisy S n).copies j) (S.graphSignal s) _ (noisy S n).cost]

theorem pad_cost (j : ℕ) :
    S.enrich (S.padded B j) t = ((S.data B s).both ((noisy S n).copies j)).cost
      (S.model.iid n) / n := by
  rw [S.enrich_cost _ s,data,padded,Signal.cost_swap]
  rfl

include s in
theorem pad_start : S.enrich (S.padded B 0) t = S.enrich B t := by
  rw [S.pad_cost B s,S.enrich_cost _ s,Signal.cost_both]
  simp only [Signal.copies_zero,after,expect_const,add_zero]

theorem pad_step (j : ℕ) :
    S.enrich (S.padded B (j+1)) t - S.enrich (S.padded B j) t = S.noiseSlope B s j / n := by
  rw [S.pad_cost B s,S.pad_cost B s,Signal.future_cost,← sub_div,add_sub_cancel_left]; rfl

theorem average_gain (j k m : ℕ) [NeZero m] :
    (uniform (Fin m)).expect (fun i =>
      S.gainNoise (S.data (S.padded B (j+i.val)) s) k) ≤ k*(4*S.upper^2)/m := by
  simp only [S.noise_gain,expect_uniform,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_range (f := fun i => S.noiseSlope B s (j+i+k)-S.noiseSlope B s (j+i))]
  exact Signal.sum_increments (S.noise_bounds B s) _ _ _

end Sym
end Astra
