module
public import Visibility.RatioTangent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

theorem atom_deriv (hd : 0 < d) (g h : L → ℝ) (s : ℝ) (hg : Box d b (line g h s))
    (x : Fin k → L) : HasDerivAt (fun t => atom hd (line g h t) x)
      (atom hd (line g h s) x * (score hd (line g h s) h +
        ∑ i, influence hd (line g h s) h (x i))) s := by
  have hp := product_deriv (s := s) (fun i t => factor hd (line g h t) (x i))
    (fun i => influence hd (line g h s) h (x i)) (fun i => factor_deriv hd g h s hg _)
  have he : price (line g h s) * score hd (line g h s) h = price h := by
    rw [score,mul_left_comm,price_inverse hd (fun i => (half_le_self hd.le).trans (hg i).1),mul_one]
  simp only [atom_product]
  convert (price_deriv g h s).mul hp using 1
  rw [mul_add,mul_right_comm _ _ (score ..),he]
  ring

theorem score_distribution (hd : 0 < d) (hg : Box d b g) (h : L → ℝ) :
    score hd g h = ∑ a, (h a/g a) • factor hd g a := by
  ext u
  rw [score,ContinuousMap.mul_apply,ContinuousMap.sum_apply]
  change (∑ a, h a*u.val a) * (max (d/2) (linearTest g u))⁻¹ = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [ContinuousMap.smul_apply,smul_eq_mul,factor_apply,ratio,div_eq_mul_inv (g a * _)]
  have hp := hd.trans_le (hg a).1
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hp.ne']

def relativeSum (g h : L → ℝ) (x : Fin k → L) := ∑ i, h (x i)/g (x i)

theorem tangent_eq (hd : 0 < d) (hg : Box d b g) (h : L → ℝ) (x : Fin k → L) :
    atom hd g x * (score hd g h + ∑ i, influence hd g h (x i)) =
    relativeSum g h x • atom hd g x +
      (1-(k:ℝ)) • ∑ a, (h a/g a) • atom hd g (Fin.cons (α := fun _ => L) a x) := by
  have he (a : L) : atom hd g (Fin.cons (α := fun _ => L) a x) = atom hd g x * factor hd g a := by
    rw [atom_product,atom_product,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    ring
  simp only [he]
  rw [show (∑ a, (h a/g a) • (atom hd g x * factor hd g a)) =
      atom hd g x * score hd g h by
    rw [score_distribution hd hg,Finset.mul_sum]
    simp only [mul_smul_comm]]
  rw [show (∑ i, influence hd g h (x i)) =
        relativeSum g h x • (1:C(Msg L,ℝ)) - (k:ℝ) • score hd g h by
    simp only [influence,relativeSum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Finset.sum_smul,Nat.cast_smul_eq_nsmul]]
  rw [mul_add,mul_sub,mul_smul_comm,mul_one,mul_smul_comm,sub_smul,one_smul]
  abel

end ReplicaMetric
end Visibility
