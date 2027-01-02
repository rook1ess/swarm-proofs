module
public import Visibility.SignalGrowth

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

theorem no_concave_tail (u : ℤ → ℝ) (h : Antitone u) (hl : Tendsto u atTop (𝓝 0))
    (he : ∀ᶠ z in atTop, u (z-1) + u (z+1) < 2*u z) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let d := fun z => u (z+1) - u z
  have hd (z) (hz : N ≤ z) : d z < d (z-1) := by
    unfold d
    rw [sub_add_cancel]
    linarith [hN z hz]
  have hn : d N < 0 := (hd N le_rfl).trans_le
    (sub_nonpos.mpr (h (show N-1 ≤ N-1+1 by omega)))
  have hb (n : ℕ) : d (N+n) ≤ d N := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply le_trans (hd _ (by omega)).le
      rw [show N+((n+1:ℕ):ℤ)-1 = N+n by omega]
      exact ih
  have ht : Tendsto d atTop (𝓝 0) := by
    have hx := (hl.comp (tendsto_atTop_add_const_right _ (1:ℤ) tendsto_id)).sub hl
    rw [sub_zero] at hx
    exact hx
  exact hn.not_ge (le_of_tendsto (ht.comp (tendsto_atTop_add_const_left _ N
    (tendsto_natCast_atTop_atTop (R := ℤ)))) (Eventually.of_forall hb))

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) (f : L → ℝ) {t : ℝ}

theorem full_energy (hf : f ≠ 0) : 0 < energy f M.top.val := by
  change 0 < energy f M.fullLaw
  rw [energy,M.full_eval (g := fun u => (linearTest f u)^2) ((linear_cont f).pow 2)]
  simp only [linear_vertex,expect]
  obtain ⟨a,ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (M.prior.nonneg _) (sq_nonneg _))
    ⟨a,Finset.mem_univ _,mul_pos (M.full a) (sq_pos_of_ne_zero ha)⟩

theorem block_energy (x : Spatial.Line M) (z : ℤ) :
    energy f (Spatial.smooth M 1 x z).val =
      (energy f (x z).val + (energy f (x (z+1)).val + energy f (x (z-1)).val))/3 := by
  unfold energy Spatial.smooth
  rw [M.pool_eval _ _ (g := fun u => (linearTest f u)^2) ((linear_cont f).pow 2)]
  change (uniform (Spatial.Step 1)).expect (fun i => energy f (x (z+Spatial.shift i)).val) = _
  rw [Spatial.block_steps 1 z (fun i => energy f (x i).val)]
  norm_num [Spatial.block,energy]

theorem blend_energy (r : Portion) (a b : M.Domain) :
    energy f (M.blend r a b).val =
      (1-r.val)*energy f a.val + r.val*energy f b.val :=
  M.blend_eval _ _ _ ((linear_cont _).pow 2)

end SBM

namespace Spatial.Chain
open scoped SBM
variable {L : Type*} [Fintype L] {M : SBM L} (C : Chain M) (f : L → ℝ)
    (r : Portion) {t : ℝ}

theorem input_energy (h0 : energy f C.low.val = 0) (z : ℤ) :
    energy f (C.input 1 r (C.profile 1) z).val =
      r.val * ((energy f (C.profile 1 z).val +
      (energy f (C.profile 1 (z+1)).val + energy f (C.profile 1 (z-1)).val))/3) := by
  rw [input,M.blend_energy,h0,M.block_energy,mul_zero,zero_add]

theorem input_above (z : ℤ) : C.low ≤ C.input 1 r (C.profile 1) z := by
  have h := smooth_mono M 1
    (show (fun _ => C.low) ≤ C.profile 1 from C.above_low 1) z
  rw [smooth_const] at h
  exact (M.blend_bounds r h).1

theorem profile_pos (ht : 0 < t) (hc : C.T = M.iterateBP ht.le ∘ M.blend r C.low)
    {e D : ℝ} (he : M.Eigen f e) (he' : e ≠ 0) (hD : ∀ a, M.degree a ≤ D)
    (h0 : energy f C.low.val = 0) (hs : 0 < energy f C.seed.val) (hr : 0 < r.val)
    (z : ℤ) : 0 < energy f (C.profile 1 z).val := by
  have h (n : ℕ) : 0 < energy f (C.profile 1 n).val := by
    induction n with
    | zero => rw [C.boundary 1 (by simp : ((0:ℕ):ℤ) ≤ 0)]; exact hs
    | succ n ih =>
      let z := ((n+1:ℕ):ℤ)
      have hz : 0 < z := by unfold z; omega
      have hp : 0 < energy f (C.input 1 r (C.profile 1) z).val := by
        rw [C.input_energy f r h0,show z-1 = n by unfold z; omega]
        exact mul_pos hr (div_pos (add_pos_of_nonneg_of_pos (energy_nonneg _ _)
          (add_pos_of_nonneg_of_pos (energy_nonneg _ _) ih)) (by norm_num))
      have h' := C.inside 1 hz
      rw [hc] at h'
      change 0 < energy f (C.profile 1 z).val
      rw [← h']
      exact M.output_positive f ht he he' hD h0 (C.input 1 r (C.profile 1) z).property (C.input_above r z) hp
  rcases le_or_gt z 0 with hz | hz
  · rw [C.boundary 1 hz]; exact hs
  · simpa only [Int.toNat_of_nonneg hz.le] using h z.toNat

end Spatial.Chain
end Visibility
