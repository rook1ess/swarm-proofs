module
public import Visibility.PairOsc

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
variable {X : Type*} [Fintype X] {m k : ℕ} [NeZero m] {b c d : ℝ}

theorem scaled_fluctuation (P : FiniteLaw X) (f : X → ℝ) (hd : 0 ≤ d)
    (hv : c^2 * P.covariance f f ≤ d^2) :
    P.expect (fun x => |c*f x - c*P.expect f|) ≤ d := by
  rw [← sq_le_sq₀ (expect_nonneg _ (fun _ => abs_nonneg _)) hd]
  apply (P.sq_expect_le_expect_sq _).trans
  simp only [sq_abs,← mul_sub,mul_pow,expect_mul_left]
  simpa only [covariance_centered,← sq] using hv

theorem add_bias (P : FiniteLaw X) {f : X → ℝ} {a u : ℝ}
    (h : P.expect (fun x => |f x-a|) ≤ b) (ha : |a-u| ≤ d) :
    P.expect (fun x => |f x-u|) ≤ b+d := by
  apply (P.expect_mono (fun x => abs_sub_le (f x) a u)).trans
  rw [expect_add,expect_const]
  exact add_le_add h ha

theorem div_root (hb : 0 ≤ b) (h : m ≤ k) : b/k ≤ b/Real.sqrt m := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  refine div_le_div_of_nonneg_left hb (by positivity) ?_
  apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr h)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

theorem pair_fluctuation (P : FiniteLaw X) (f : X → X → ℝ) (hb : 0 ≤ b)
    (hf : ∀ x y, f x y ∈ Set.Icc (0:ℝ) b) :
    (FiniteLaw.pi (fun _ : Fin m => P)).expect
      (fun x => |(2/(m:ℝ)^2)*oriented f x - P.expect (fun u => P.expect (f u))|) ≤
      3*b/Real.sqrt m := by
  classical
  have hx : Nonempty X := by
    by_contra! h
    have he := P.total
    simp at he
  let Q := FiniteLaw.pi (fun _ : Fin m => P)
  let a := P.expect (fun u => P.expect (f u))
  have ha : |a| ≤ b :=
    abs_expect_le P fun x => abs_expect_le P fun y => by
      rw [abs_of_nonneg (hf x y).1]
      exact (hf x y).2
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hv := variance_coarse (fun _ : Fin m => P) (oriented_osc hb hf)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  have hl : (2/(m:ℝ)^2)^2 * Q.covariance (oriented f) (oriented f) ≤
      (2*b/Real.sqrt m)^2 := by
    apply (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq
    rw [div_pow (2*b),Real.sq_sqrt hm.le]
    field_simp
  have he : 2/(m:ℝ)^2*Q.expect (oriented f) - a = -a/m := by
    rw [div_mul_eq_mul_div,oriented_mean]
    change (((m:ℝ)^2-m)*a)/_ - a = _
    field_simp
    ring
  have hs : |2/(m:ℝ)^2*Q.expect (oriented f) - a| ≤ b/Real.sqrt m := by
    rw [he,abs_div,abs_neg,abs_of_pos hm]
    exact (div_le_div_of_nonneg_right ha hm.le).trans (div_root hb le_rfl)
  exact (add_bias Q (scaled_fluctuation Q _ (by positivity) hl) hs).trans_eq (by ring)

end RecoveryFit
end Visibility
