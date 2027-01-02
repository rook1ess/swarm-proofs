module
public import Visibility.GaussianPowers
public import Visibility.WickVector

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Function
variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
    {P : FiniteLaw I} {Z : I → ℝ} {N m : ℕ} {a C : ℝ}

def Radial (P : FiniteLaw I) (N : ℕ) (T : (D → I) → ℝ) (C : ℝ) :=
  ∀ m, 2*m ≤ N → (iid P D).expect (fun x => T x ^ m) ≤ C*pairs m

theorem radial_base (h : NormalMoments P Z N) (i : D) :
    Radial P N (fun x => Z (x i) ^ 2) 1 := by
  intro m hm
  rw [iid,← average_invariant (fun _ : D => P) i]
  unfold average
  simp only [update_self,expect_const,one_mul,evenMoment h hm,le_refl]

theorem radial_insert (h : NormalMoments P Z N) {T : (D → I) → ℝ}
    (i : D) (hi : ∀ x u, T (update x i u) = T x) (hC : 0 ≤ C)
    (ht : Radial P N T C) (ha : 0 ≤ a) (hu : a < 1) :
    Radial P N (fun x => a * (Z (x i))^2 + T x) (C/(1-a)) := by
  intro m hm
  let W := iid P D
  have he (j) (hj : j ≤ m) :
      W.expect (fun x => (a*Z (x i)^2)^j * T x^(m-j) * m.choose j) ≤ a^j * (C*pairs m) := by
    unfold W iid
    rw [← average_invariant (fun _ : D => P) i]
    unfold average
    simp only [update_self,hi,mul_pow,expect_mul_right,expect_mul_left,
      evenMoment h (show 2*j ≤ N by omega)]
    have hf := ht (m-j) (by omega)
    have hj' := pairs_pos j
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (show 0 ≤ a^j*pairs j by positivity))
      (Nat.cast_nonneg (m.choose j)))
    linarith only [mul_le_mul_of_nonneg_left (pair_choose m hj)
      (show 0 ≤ a^j*C by positivity)]
  simp only [add_pow,expect_sum]
  apply (Finset.sum_le_sum (fun j hj => he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).trans
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (geom_partial ha hu m)
    (mul_nonneg hC (pairs_pos _).le)).trans_eq (by ring)

def radius4 (Z : I → ℝ) (a b c : ℝ) (x : Fin 4 → I) :=
  c * Z (x 3)^2 + (b * Z (x 2)^2 + (a * Z (x 1)^2 + Z (x 0)^2))

theorem four_bound (h : NormalMoments P Z N) {b c : ℝ}
    (ha : a ∈ Set.Ico (0:ℝ) 1) (hb : b ∈ Set.Ico (0:ℝ) 1) (hc : c ∈ Set.Ico (0:ℝ) 1)
    (hm : 2*m ≤ N) :
    (iid P (Fin 4)).expect (fun x => radius4 Z a b c x ^ m) ≤
      1/(1-a)/(1-b)/(1-c)*pairs m := by
  have h₁ := radial_insert h (1 : Fin 4) (T := fun x => Z (x 0)^2)
    (fun _ _ => by simp) zero_le_one (radial_base h 0) ha.1 ha.2
  have h₂ := radial_insert h (2 : Fin 4) (T := fun x => a*Z (x 1)^2 + Z (x 0)^2)
    (fun _ _ => by simp) (div_nonneg zero_le_one (sub_pos.mpr ha.2).le) h₁ hb.1 hb.2
  exact radial_insert h (3 : Fin 4) (T := fun x => b*Z (x 2)^2 + (a*Z (x 1)^2 + Z (x 0)^2))
    (fun _ _ => by simp) (div_nonneg (div_nonneg zero_le_one (sub_pos.mpr ha.2).le)
      (sub_pos.mpr hb.2).le) h₂ hc.1 hc.2 m hm

end Quadrature
end Visibility
