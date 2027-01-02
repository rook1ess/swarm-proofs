module
public import Visibility.PowerExpansion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable (D E : Dual L) (M : SBM L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)

def tailRate (d b r : ℝ) := (1-d/b)*r^2

def prefactor (hd : 0 < d) (b r : ℝ) := (radius D hd b r/d)*(radius E hd b r/d)

include hb hr in
theorem prefactor_nonneg : 0 ≤ prefactor D E hd b r :=
  mul_nonneg (div_nonneg (radius_nonneg _ hd hb hr) hd.le)
    (div_nonneg (radius_nonneg _ hd hb hr) hd.le)

include hb hr in
theorem moment_power (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (k : ℕ) :
    |pair D E (complement M b ^ k)| ≤ prefactor D E hd b r * tailRate d b r ^ k := by
  have hp : 0 ≤ 1-d/b := sub_nonneg.mpr ((div_le_one (hd.trans_le hb)).mpr hb)
  rw [complement_expand]
  simp only [map_sum,map_smul,smul_eq_mul,pair_tensor]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (x y : Fin k → L) :
      |interaction M b x y * (D (monomial x)*E (monomial y))| ≤
      (1-d/b)^k * (|D (monomial x)| * |E (monomial y)|) := by
    rw [abs_mul,abs_mul _ (E _)]
    exact mul_le_mul_of_nonneg_right (interaction_bound M hd hw x y) (by positivity)
  apply (Finset.sum_le_sum fun x _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => h x y)).trans
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  have hn := radius_nonneg D hd hb hr
  have he := mul_le_mul (monomial_sum D hd hb hr k) (monomial_sum E hd hb hr k)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg hp k)).trans_eq
  rw [tailRate,mul_pow,show (r^2)^k = (r^k)^2 by rw [← pow_mul,mul_comm,pow_mul]]
  unfold prefactor;ring

end ReplicaMetric
end Visibility
