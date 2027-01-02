module
public import Visibility.MatchedSampling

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

def lowGate (W : Side X Y) (p : ℝ) :=
  if h : p ∈ Set.Ioo (0:ℝ) 1 then gate W h else gate W (p := 1/2) (by norm_num)

def packet (H : Side L Y) (n : ℕ) (z p : ℝ) :=
  copies (lowGate H (p/n)) (slots (n*z) p)

variable [NeZero n] (H : Side L Y) (G : Eval (Labels n L)) (Q : FiniteLaw (Labels n L))
  (U : Side (Labels n L) Z) {z : ℝ}

include hp in
theorem local_probability (n : ℕ) [NeZero n] : p/n ∈ Set.Ioo (0:ℝ) 1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have he : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact ⟨div_pos hp.1 he,(div_lt_one he).mpr (hp.2.trans_le (by exact_mod_cast hn))⟩

include hp in
theorem packet_error (hz : 0 ≤ z) (hB : 0 ≤ B) (hG : ∀ Q, |G Q| ≤ B) :
    |condition (U.append ((packet H n z p).column n)).kernel G Q -
      activated Q U (site H n) G p (slots (n*z) p)| ≤ n*z*p*(2*B) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hl := local_probability hp n
  have hr : (n:ℝ)*(p/n) ∈ Set.Ioo (0:ℝ) 1 := by rw [mul_div_cancel₀ _ hn.ne'];exact hp
  have he := precondition hl H G Q hr U hG (slots (n*z) p)
  rw [mul_div_cancel₀ _ hn.ne'] at he
  rw [packet,lowGate,dite_eq_left hl]
  apply he.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slots_upper (mul_nonneg hn.le hz) hp.1) hp.1.le)
      (mul_nonneg zero_le_two hB))
  exact le_of_eq (by field_simp)

theorem packet_limit (hz : 0 ≤ z) (hG : Limited G) :
    Tendsto (fun p => condition (U.append ((packet H n z p).column n)).kernel G Q)
      (𝓝[>] 0) (𝓝 (observed Q U (site H n) n G z)) := by
  obtain ⟨B,hB,h⟩ := hG
  have hl := activated_limit Q U (site H n) G ⟨B,hB,h⟩
    (slots_limit (mul_nonneg (Nat.cast_nonneg n) hz))
  have hh : Tendsto (fun p => condition (U.append ((packet H n z p).column n)).kernel G Q -
      activated Q U (site H n) G p (slots (n*z) p)) (𝓝[>] 0) (𝓝 0) := by
    have he := (gate_zero.const_mul (n*z)).mul_const (2*B)
    rw [mul_zero,zero_mul] at he
    apply squeeze_zero_norm' _ he
    filter_upwards [positive_gate] with p hp
    rw [Real.norm_eq_abs]
    exact packet_error hp H G Q U hz hB h
  simpa only [sub_add_cancel,zero_add,observed] using hh.add hl

end MarkFlow
end Visibility
