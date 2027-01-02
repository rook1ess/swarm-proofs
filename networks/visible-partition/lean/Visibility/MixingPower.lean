module
public import Visibility.MixtureTensor

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

namespace Mixer
variable {a : ℝ} (P : Mixer L a) (D : Dual L)

theorem split_sum (F : (Fin (k+1) → L) → ℝ) :
    ∑ w, F w = ∑ x : Fin k → L, ∑ i, F (Fin.cons (α := fun _ => L) i x) := by
  let e := Fin.consEquiv (n := k) (fun _ => L)
  rw [← e.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem mixed_step (hd : 0 < d) (g : L → ℝ) (k m : ℕ) :
    P.mixed D hd g (k+1) m ≤ a*P.mixed D hd g k m + (1-a)*P.mixed D hd g k (m+1) := by
  rw [mixed,mixed,mixed,split_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_comm,split_sum (k := m),Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  simp only [P.add_output,map_add,map_smul,map_sum,smul_eq_mul]
  exact P.project _ _

def contraction (a r : ℝ) := a+(1-a)*r

theorem contraction_lt (ha : 0 < a) (hr : 1 < r) : contraction a r < r := by
  unfold contraction
  nlinarith

theorem mixed_bound (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hg : Box d b g) (k m : ℕ) :
    P.mixed D hd g k m ≤ radius D hd b r * r^m * (contraction a r)^k := by
  induction k generalizing m with
  | zero =>
    rw [mixed_zero,pow_zero,mul_one]
    exact sheet_peak D hd hb hr hg _
  | succ k ih =>
    apply (P.mixed_step D hd g k m).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih m) ha)
      (mul_le_mul_of_nonneg_left (ih (m+1)) (sub_nonneg.mpr ha'))).trans_eq
    rw [pow_succ,pow_succ]
    unfold contraction
    ring

def test (hd : 0 < d) (g : L → ℝ) (x : Fin k → L) :=
  price g * ∏ i, P.output hd g (x i)

theorem test_bound (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hg : Box d b g) (k : ℕ) :
    (∑ x : Fin k → L, |D (P.test hd g x)|) ≤ radius D hd b r * (contraction a r)^k := by
  have he := P.mixed_bound D hd hb hr ha ha' hg k 0
  simpa [mixed,test,partialTest,atom_product] using he

end Mixer
end ReplicaMetric
end Visibility
