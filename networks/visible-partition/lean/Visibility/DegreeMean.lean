module
public import Visibility.ComplexMean
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
variable {X : Type*} [Fintype X] {d : X → ℕ} {m : ℕ} {B : ℝ} {T : X → ℝ}

theorem weighted_geom (hm : 0 < m) (hd : ∑ i, d i = m)
    (ht : ∀ i, 0 ≤ T i) (he : ∑ i, (d i:ℝ)*T i ≤ m*B) :
    ∏ i, T i^d i ≤ B^m := by
  have hc : ∑ i, (d i:ℝ) = (m:ℝ) := by exact_mod_cast hd
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp : 0 ≤ ∏ i, T i ^ d i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (ht i) _
  have hg := Real.geom_mean_le_arith_mean Finset.univ (fun i => (d i:ℝ)) T
    (fun _ _ => Nat.cast_nonneg _) (hc.symm ▸ hm' : 0 < ∑ i, (d i:ℝ)) (fun i _ => ht i)
  simp only [hc,Real.rpow_natCast] at hg
  have hgb := hg.trans ((div_le_iff₀ hm').mpr (he.trans_eq (mul_comm _ _)))
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hgb m
  rwa [Real.rpow_inv_natCast_pow hp hm.ne'] at hh

theorem weighted_root (hm : 0 < m) (hd : ∑ i, d i = 2*m) (hb : 0 ≤ B)
    (ht : ∀ i, 0 ≤ T i) (he : ∑ i, (d i:ℝ)*T i ≤ 2*m*B) :
    ∏ i, Real.sqrt (T i)^d i ≤ B^m := by
  have H := weighted_geom (by omega : 0 < 2*m) hd ht (B := B) (by push_cast;exact he)
  have hp : 0 ≤ ∏ i, Real.sqrt (T i)^d i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (Real.sqrt_nonneg _) _
  rw [← sq_le_sq₀ hp (pow_nonneg hb _),← Finset.prod_pow,← pow_mul,mul_comm m 2]
  apply le_trans _ H
  exact le_of_eq (Finset.prod_congr rfl fun i _ => by
    rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (ht i)])

end Quadrature
end Visibility
