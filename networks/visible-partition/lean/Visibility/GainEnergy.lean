module
public import Visibility.Balance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Spatial
open scoped SBM
variable {L : Type*} [Fintype L] {M : SBM L} {t : ℝ}

theorem block_sum (w : ℕ) (z : ℤ) (f : ℕ → ℤ → ℝ) (n : ℕ) :
    block w z (fun j => ∑ k ∈ Finset.range n, f k j) =
      ∑ k ∈ Finset.range n, block w z (f k) := by
  unfold block
  simp only [Finset.sum_add_distrib]
  congr 2 <;> exact Finset.sum_comm

theorem block_lim (w : ℕ) (z : ℤ) {f : ℕ → ℤ → ℝ} {g : ℤ → ℝ}
    (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j))) :
    Tendsto (fun n => block w z (f n)) atTop (𝓝 (block w z g)) :=
  (h z).add (tendsto_finsetSum _ fun _ _ => (h _).add (h _))

namespace Chain
variable (C : Chain M) (w : ℕ) (r : Portion)

def input (x : Line M) (z : ℤ) := M.blend r C.low (smooth M w x z)

theorem input_mono {x y : Line M} (h : x ≤ y) : C.input w r x ≤ C.input w r y :=
  fun z => M.blend_mono r _ (smooth_mono M w h z)

theorem input_start (z : ℤ) (hz : (w:ℤ) < z) : C.input w r C.start z = C.low := by
  have he (i : Step w) : C.start (z+shift i) = C.low := by
    rw [start,ite_eq_right]
    cases i with
    | none => simp only [shift]; omega
    | some i =>
      rcases i with ⟨b,j⟩
      cases b <;> simp only [shift] <;> omega
  rw [input,smooth,funext he,M.pool_const,M.blend_self]

theorem pair_step (z : ℤ) (k : ℕ) :
    M.pair (C.orbit w (k+1) z) (C.input w r (C.orbit w (k+1)) z) -
    M.pair (C.orbit w (k+1) z) (C.input w r (C.orbit w k) z) =
    r.val * block w z (fun i => C.gain w z i k) / (2*w+1:ℝ) := by
  let a := C.orbit w (k+1) z
  have he : block w z (fun i => C.gain w z i k) / (2*w+1:ℝ) =
      M.pair a (smooth M w (C.orbit w (k+1)) z) - M.pair a (smooth M w (C.orbit w k) z) := by
    rw [← block_steps,smooth,smooth,M.pair_pool,M.pair_pool,← expect_sub]
    rfl
  rw [mul_div_assoc,he,input,input,M.pair_blend,M.pair_blend]
  unfold a
  ring

theorem energy_step (ht : 0 ≤ t) (hc : C.T = M.iterateBP ht ∘ M.blend r C.low)
    (z : ℤ) (hz : 0 < z) (k : ℕ) :
    t*r.val / (2*w+1:ℝ) * block w z (fun i => C.gain w z i k) ≤
    M.psi t (C.input w r (C.orbit w (k+1)) z).val -
      M.psi t (C.input w r (C.orbit w k) z).val := by
  let x := C.input w r (C.orbit w k) z
  let y := C.input w r (C.orbit w (k+1)) z
  have ho : x ≤ y := C.input_mono w r (C.grows w (Nat.le_succ k)) z
  have he : M.iterateBP ht x = C.orbit w (k+1) z := by
    rw [C.succ w k,next,ite_eq_right hz.not_ge,hc]
    rfl
  have hs := M.psi_support ht x.property y.property (.inl ho)
  change t * (M.pair (M.iterateBP ht x) y - M.pair (M.iterateBP ht x) x) ≤ _ at hs
  rw [he,C.pair_step w r z k] at hs
  exact le_trans (by ring_nf; exact le_rfl) hs

theorem energy_site (ht : 0 ≤ t) (hc : C.T = M.iterateBP ht ∘ M.blend r C.low)
    (z : ℤ) (hz : (w:ℤ) < z) :
    t*r.val / (2*w+1:ℝ) * block w z (C.totalGain w z) ≤
    M.psi t (C.input w r (C.profile w) z).val - M.psi t C.low.val := by
  have hl := block_lim w z (f := fun n j => C.partialGain w z j n) (C.gain_limit w z)
  have hy : Tendsto (fun n => M.psi t (C.input w r (C.orbit w n) z).val) atTop
      (𝓝 (M.psi t (C.input w r (C.profile w) z).val)) :=
    (M.psi_continuous ht).continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp
      ((M.blend_cont r C.low).continuousAt.tendsto.comp
        ((smooth_cont M w z).continuousAt.tendsto.comp (C.profile_limit w))))
  apply le_of_tendsto_of_tendsto (hl.const_mul _) (hy.sub_const _)
  refine Eventually.of_forall fun n => ?_
  have h := Finset.sum_le_sum (s := Finset.range n) fun k _ =>
    C.energy_step w r ht hc z (by omega) k
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => M.psi t (C.input w r (C.orbit w k) z).val),
    C.zero,C.input_start w r z hz] at h
  dsimp only [partialGain]
  rw [block_sum w z (fun k j => C.gain w z j k)]
  exact h

end Chain
end Spatial
end Visibility
