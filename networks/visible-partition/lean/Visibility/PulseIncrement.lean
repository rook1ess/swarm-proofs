module
public import Visibility.PulsePotential

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
universe v u
open Real Visibility.Star
variable {L : Type u} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

variable {T U D s z : ℝ}


variable {c ρ C ε : ℝ}

theorem nextSmall (sm : Small (t/n) b) (ht : 0 < t) : Small (t/((n+1:ℕ):ℝ)) b := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  exact sm.reduce (div_pos ht (by positivity))
    (div_le_div_of_nonneg_left ht.le hn (Nat.cast_le.mpr (Nat.le_succ n)))

def clockBurden (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) (z : ℝ) :=
  observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n Side.burden z

def priceJump (n : ℕ) [NeZero n] (t z : ℝ) :=
  ((n+1:ℕ):ℝ)*priceGraph M W H (n+1) t z - n*priceGraph M W H n t z

omit [Nonempty L] in
theorem burden_nonneg (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) (hz : 0 ≤ z) :
    0 ≤ clockBurden M W H sm hu z :=
  observed_nonneg _ _ _ (Nat.cast_nonneg n) hz
    (limited_dependence (labelsAt n) (uniform (Fin n))) (fun _ => dependence_nonneg _ _ _)

omit [DecidableEq L] [Nonempty L] in
theorem jump_limit (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (ht : 0 < t) (hz : 0 ≤ z) :
    Tendsto (fun p =>
      (augmented W H (n+1) z p).graphPrice M t (M.iid (n+1)) -
      (augmented W H (n+1) z p).graphPrice M t (M.iid n))
      (𝓝[>] 0) (𝓝 (priceJump M W H n t z)) :=
  (total_price_limit M (nextSmall sm ht) W H hu _ hz).sub
    (total_price_limit M sm W H hu _ hz)

omit [Nonempty L] in
theorem pulse_increment (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hε : 0 < ε)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hp : 0 < ρ)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (hc : b ≤ c) (hi : d⁻¹ ≤ c) (h₂ : 2 ≤ c)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hH : MomentBound H C) (T U : ℝ) :
    let K := D*exp (U*C)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
    ∀ (n : ℕ) [NeZero n] (t : ℝ) (ht : 0 < t), t ≤ T → ∀ sm : Small (t/n) b,
      ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W D →
      ∀ z : ℝ, ∀ hz : 0 ≤ z, z ≤ U →
      let hs := nextSmall sm ht
      let hu := fun a i => (hw a i).2
      priceJump M W H n t z ≤
        pulsePotential M W H t hz (clockLaw M W H (n+1) t z) + ε +
          Side.vertexError M n t b d ρ c K A B (clockBurden M W H hs hu z)
            (clockDispersion M W H hs hu z hd r) := by
  intro K
  obtain ⟨A,B,ha,hb',h⟩ := Side.vertex_upper M T K hd hb hr hε hw hp hρ hc hi h₂
    (mul_nonneg hD (exp_pos _).le)
  refine ⟨A,B,ha,hb',?_⟩
  intro n _ t ht hT sm Y _ W hW z hz hU hs hu
  have hp' := pulse_potential_tends M W H (n+1) ht.le hz (clock_law_limit M W H hs hu hz)
  have hh := (dependence_limit M hs W H hu hz).prodMk_nhds
    (clock_dispersion_limit M W H hs hu hz hd hb hr)
  have he := (Side.vertex_error_cont M (ρ := ρ) n t b d c K A B).continuousAt.tendsto.comp hh
  apply le_of_tendsto_of_tendsto (jump_limit M W H sm hu ht hz) ((hp'.add_const ε).add he)
  filter_upwards [augmented_moment (n := n+1) hH hC hW hz hU] with p hq
  exact h n t ht hT sm _ hq

end ReplicaMetric
end Visibility
