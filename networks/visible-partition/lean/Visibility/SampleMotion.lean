module
public import Visibility.ReplicaTest

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

theorem samples_move (u v : Msg L) {F : (Fin k → L) → ℝ} (hf : ∀ x, |F x| ≤ 1) :
    |(samples u k).expect F-(samples v k).expect F| ≤ k*distance₁ u v := by
  induction k with
  | zero =>
    have h (x : Fin 0 → L) : F x = F Fin.elim0 := congrArg F (Subsingleton.elim _ _)
    rw [funext h,expect_const,expect_const]
    simp
  | succ k ih =>
    let U : FiniteLaw L := ⟨u.val,u.property.1,u.property.2⟩
    let V : FiniteLaw L := ⟨v.val,v.property.1,v.property.2⟩
    let f := fun (x : Fin k → L) (a : L) => F (Fin.cons (α := fun _ => L) a x)
    have h (x : Fin k → L) : |U.expect (f x)-V.expect (f x)| ≤ distance₁ u v := by
      rw [expect,expect,← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf _)
    have h₁ (x : Fin k → L) : |V.expect (f x)| ≤ 1 := V.abs_expect_le fun _ => hf _
    rw [samples,samples,expect_cons,expect_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    apply (abs_sub_le _ ((samples u k).expect fun x => V.expect (f x)) _).trans
    apply add_le_add _ (ih h₁)
    change |(samples u k).expect (fun x => U.expect (f x)) -
      (samples u k).expect (fun x => V.expect (f x))| ≤ _
    rw [← expect_sub]
    exact abs_expect_le _ h

theorem tilt_joint (hd : 0 < d) (hg : Box d b g) (u v : Msg L) :
    jointGap (linearTest g u) (linearTest g v) (tilted hd hg u) (tilted hd hg v) ≤
    b*distance₁ u v := by
  rw [jointGap,distance₁,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [ratio_weight,ratio_weight,← mul_sub,abs_mul,abs_of_pos (hd.trans_le (hg a).1)]
  exact mul_le_mul_of_nonneg_right (hg a).2 (abs_nonneg _)

theorem listTest_lip (hd : 0 < d) (hg : Box d b g) {F : (Fin k → L) → ℝ}
    (hf : ∀ x, |F x| ≤ 1) (u v : Msg L) :
    |listTest hd g F u - listTest hd g F v| ≤ ((1+2*k)*b)*distance₁ u v := by
  let p := tilted hd hg u
  let q := tilted hd hg v
  let T := fun x => (samples x k).expect F
  let x := linearTest g u
  let y := linearTest g v
  have hy : 0 < y := hd.trans_le (range_mean hg v).1
  have hx := (mass_gap x y p q).trans (tilt_joint hd hg u v)
  have hv := (root_gap x y p q).trans (mul_le_mul_of_nonneg_left (tilt_joint hd hg u v) two_pos.le)
  have he : |T p| ≤ 1 := abs_expect_le _ hf
  rw [listTest_eval hd hg,listTest_eval hd hg]
  change |x*T p-y*T q| ≤ _
  apply (abs_sub_le _ (y*T p) _).trans
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos hy]
  apply (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) he).trans hx)
    (mul_le_mul_of_nonneg_left (samples_move p q hf) hy.le)).trans
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) k)]

end ReplicaMetric
end Visibility
