module
public import Visibility.GridRisk

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable [DecidableEq L] {N : ℕ}

theorem grid_peak (D : Dual L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hN : b ≤ d/(2*(1+r))*N) :
    ∃ k, radius D hd b r ^ 2 ≤ 8*meshSum D hd b r N k := by
  by_contra! h
  have he := grid_domination D hd hb hr hN (U := radius D hd b r ^ 2/8)
    (fun k => by linarith only [h k])
  have hp : 0 ≤ meshSum D hd b r N 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [he,h 0,hp]

variable {X : Type*} [Fintype X] (p : FiniteLaw X) (A : X → Dual L) {R : ℝ}

theorem radius_risk (hs : SmallTests p A R) (hR : 0 ≤ R)
    (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hN : b ≤ d/(2*(1+r))*N) :
    p.expect (fun x => radius (A x) hd b r ^ 2) ≤
      (8*∑' k, geometricCost N (Fintype.card L) b r k)*R := by
  choose j hj using fun x => grid_peak (A x) hd hb hr.le hN
  let s := Finset.univ.image j
  have he (x) : radius (A x) hd b r ^ 2 ≤
      8 * ∑ k ∈ s, meshSum (A x) hd b r N k := by
    apply (hj x).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.single_le_sum (f := meshSum (A x) hd b r N)
      (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_image_of_mem j (Finset.mem_univ x))
  apply (expect_mono _ he).trans
  rw [expect_mul_left,mul_assoc]
  have hq : p.expect (fun x => ∑ k ∈ s, meshSum (A x) hd b r N k) =
      ∑ k ∈ s, p.expect (fun x => meshSum (A x) hd b r N k) := by
    simp only [expect,Finset.mul_sum];rw [Finset.sum_comm]
  rw [hq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Finset.sum_le_sum fun k _ => mesh_risk p A hs hd hb hr.le N k).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((geometric_sum N _ (hd.trans_le hb) hr).sum_le_tsum s
    fun k _ => geometric_nonneg _ _ _ _ _) hR

end ReplicaMetric
end Visibility
