module
public import Visibility.InteriorCarrier
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MonoRay
open MeasureTheory Real
variable {I : Type*} [Fintype I] {a x : I → ℝ} {s ε : ℝ} {S : Finset ℕ} {p : ℕ → ℝ}


def Fits (S : Finset ℕ) (p : ℕ → ℝ) (s ε : ℝ) :=
  ∀ y ∈ Set.Icc (0:ℝ) 1, |y^s-∑ j ∈ S, p j * y^(j:ℝ)| ≤ ε

theorem approximate (hs : 0 ≤ s) (he : 0 < ε) : ∃ S p, Fits S p s ε := by
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun y => y^s)
    (Real.continuous_rpow_const hs).continuousOn ε he
  refine ⟨Finset.range (P.natDegree+1),P.coeff,fun y hy => ?_⟩
  simp only [Real.rpow_natCast]
  rw [← Polynomial.eval_eq_sum_range,abs_sub_comm]
  exact (hP y hy).le

theorem Fits.one (h : Fits S p s ε) : |1-∑ j ∈ S, p j| ≤ ε := by
  simpa only [Real.one_rpow,mul_one] using h 1 ⟨zero_le_one,le_rfl⟩

def profile (a x : I → ℝ) (s : ℝ) := ∑ i, a i*(x i)^s

theorem profile_power (a : I → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (s : ℝ) (k : ℕ) :
    profile a x s ^ k =
      ∑ w : Fin k → I, (∏ j, a (w j)) * (∏ j, x (w j))^s := by
  have hh := Fintype.prod_sum (fun _ : Fin k => fun i => a i*(x i)^s)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  apply hh.trans
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib,Real.finsetProd_rpow _ (fun j => x (w j)) (fun _ _ => (hx _).1)]

theorem Fits.powers (h : Fits S p s ε) (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    |profile a x s ^ k-∑ n ∈ S, p n * profile a x (n:ℝ) ^ k| ≤
      ε*(∑ i, a i)^k := by
  simp only [profile_power a hx,Finset.mul_sum]
  have he : (∑ i, a i)^k = ∑ w : Fin k → I, ∏ j, a (w j) := by
    rw [← Fintype.prod_sum (fun _ : Fin k => a),Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
  rw [he,Finset.mul_sum,Finset.sum_comm (s := S),← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro w _
  have hp : 0 ≤ ∏ j, a (w j) := Finset.prod_nonneg fun _ _ => ha _
  have hv : (∏ j, x (w j)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg (fun _ _ => (hx _).1),
      Finset.prod_le_one₀ (fun _ _ => (hx _).1) (fun _ _ => (hx _).2)⟩
  simp_rw [mul_left_comm (p _) (∏ j, a (w j))]
  rw [← Finset.mul_sum,← mul_sub,abs_mul,abs_of_nonneg hp,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h _ hv) hp

end MonoRay
end Visibility
