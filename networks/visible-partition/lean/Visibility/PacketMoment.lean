module
public import Visibility.MiniatureFields

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (F : Eval X) (h : ∀ Q, |F Q| ≤ B)

variable {z a : ℝ}

omit [Fintype X] in
theorem MomentBound.append {U : Side X Y} {A : Side X Z}
    (h : MomentBound U C) (g : MomentBound A D) :
    MomentBound (U.append A) (C*D) := by
  intro x y
  rw [append_cross]
  exact mul_le_mul (h _ _) (g _ _) (cross_nonneg _ _ _)
    ((cross_nonneg U x y).trans (h x y))

omit [Fintype X] in
theorem sparse_moment (h : MomentBound W C) (hc : 0 ≤ C) (hk : (k:ℝ)*p ≤ a) :
    MomentBound (copies (gate W hp) k) (exp (a*C)) := by
  intro x y
  have hh := mul_le_mul_of_nonneg_left (h x y) hp.1.le
  have he : cross (gate W hp) x y y ≤ exp (p*C) := by
    rw [gate_cross]
    linarith only [hh,hp.1,add_one_le_exp (p*C)]
  rw [copies_cross]
  apply (pow_le_pow_left₀ (cross_nonneg _ _ _) he k).trans
  rw [← exp_nat_mul,← mul_assoc]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hc)

include hp in
omit [Fintype L] in
theorem packet_moment [NeZero n] {H : Side L Y} (h : MomentBound H C) (hc : 0 ≤ C)
    (hz : 0 ≤ z) (hu : z ≤ a) : MomentBound (packet H n z p) (exp (a*C)) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [packet,lowGate,dite_eq_left (local_probability hp n)]
  apply sparse_moment H _ h hc
  rw [← mul_div_assoc,div_le_iff₀ hn,mul_comm a]
  exact (slots_upper (mul_nonneg hn.le hz) hp.1).trans (mul_le_mul_of_nonneg_left hu hn.le)

def augmented (R : Side L Z) (H : Side L Y) (n : ℕ) (z p : ℝ) :=
  R.append (packet H n z p)

omit [Fintype L] in
theorem augmented_moment [NeZero n] {H : Side L Y} {R : Side L Z}
    (h : MomentBound H C) (hc : 0 ≤ C) (g : MomentBound R D) (hz : 0 ≤ z) (hu : z ≤ a) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), MomentBound (augmented R H n z p) (D*exp (a*C)) :=
  positive_gate.mono fun _ hp => g.append (packet_moment hp h hc hz hu)

end MarkFlow
end Visibility
