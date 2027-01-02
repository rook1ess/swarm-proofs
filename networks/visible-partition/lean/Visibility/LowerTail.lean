module
public import Visibility.ShiftBound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Spatial
open scoped SBM
variable {L : Type*} [Fintype L] {M : SBM L} {t : ℝ}

theorem Chain.cost (C : Chain M) (w : ℕ) (ht : 0 ≤ t) (hc : C.T = M.iterateBP ht) :
    M.potential t C.seed.val - M.potential t (C.tail w).val ≤ t*M.spread / (2*w+1:ℝ) := by
  let D := fun z => (2*w+1:ℝ) * M.psi t (smooth M w (C.profile w) z).val - t*C.flux w z
  have hm (z : ℤ) : D z ≤ D (z+1) := by
    unfold D
    linarith [C.shift_est w ht hc z]
  have h (k : ℕ) : D (-(w:ℤ)) ≤ D (-(w:ℤ) + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact ih.trans (hm _)
  have hu := (M.psi_continuous ht).continuousAt.tendsto.comp
    (continuous_subtype_val.continuousAt.tendsto.comp (smooth_lim M w (C.tail_limit w)))
  have hl : Tendsto D atTop
      (𝓝 ((2*w+1:ℝ)*M.psi t (C.tail w).val -
        t*((w:ℝ)*M.pair (C.tail w) (C.tail w) + M.pair C.seed (C.tail w)))) :=
    (hu.const_mul _).sub ((C.flux_end w).const_mul _)
  have he := ge_of_tendsto (hl.comp (tendsto_atTop_add_const_left _ (-(w:ℤ))
    (tendsto_natCast_atTop_atTop (R := ℤ)))) (Eventually.of_forall h)
  have ha : M.pair C.seed C.seed/2 + M.pair (C.tail w) (C.tail w)/2 -
      M.pair C.seed (C.tail w) ≤ M.spread := by
    unfold SBM.spread
    linarith [M.pair_upper C.seed C.seed,M.pair_upper (C.tail w) (C.tail w),
      M.pair_lower C.seed (C.tail w)]
  unfold D at he
  rw [C.flux_start,C.smooth_seed] at he
  have ha' := mul_le_mul_of_nonneg_left ha ht
  rw [div_eq_mul_inv]
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : (0:ℝ)<2*w+1)]
  change (M.psi t C.seed.val - t * (M.pair C.seed C.seed/2) -
    (M.psi t (C.tail w).val - t * (M.pair (C.tail w) (C.tail w)/2))) * _ ≤ _
  linarith

theorem lower_fixed (ht : 0 ≤ t) {b : M.Domain} (hb : M.Fixed t b.val) (w : ℕ) :
    M.Fixed t ((lower ht b hb).tail w).val :=
  (M.iter_eq_iff ht _).mp ((lower ht b hb).tail_fixed w)

theorem lower_cost (ht : 0 ≤ t) {b : M.Domain} (hb : M.Fixed t b.val) (w : ℕ) :
    M.potential t b.val - M.potential t ((lower ht b hb).tail w).val ≤
      t*M.spread / (2*w+1:ℝ) :=
  (lower ht b hb).cost w ht rfl

end Spatial
end Visibility
