module
public import Visibility.ProductAction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable (D E : Dual L) (M : SBM L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)

def complement (b : ℝ) : PairTest L :=
  ⟨fun z => 1-M.link z.1 z.2/b,continuous_const.sub (M.link_cont.div_const b)⟩

def interaction (b : ℝ) (x y : Fin k → L) :=
  ∏ i, (1-M.kernel (x i) (y i)/b)

theorem complement_eval (b : ℝ) (u v : Msg L) :
    complement M b (u,v) = ∑ a, u.val a * ∑ i, (1-M.kernel a i/b)*v.val i := by
  have he (a : L) : ∑ i, (1-M.kernel a i/b)*v.val i = 1-M.field a v/b := by
    simp only [sub_mul,one_mul,Finset.sum_sub_distrib,v.property.2,div_mul_eq_mul_div,
      ← Finset.sum_div,SBM.field,linearTest]
  change 1-M.link u v/b = _
  simp only [he,mul_sub,mul_one,Finset.sum_sub_distrib,u.property.2,
    ← mul_div_assoc,← Finset.sum_div,SBM.link]

theorem complement_expand (b : ℝ) (k : ℕ) :
    complement M b ^ k = ∑ x : Fin k → L, ∑ y : Fin k → L,
      interaction M b x y • tensor (monomial x) (monomial y) := by
  ext ⟨u,v⟩
  simp only [ContinuousMap.pow_apply,complement_eval,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,tensor,ContinuousMap.coe_mk,monomial,
    ContinuousMap.prod_apply,position,interaction]
  let A := fun a i => (1-M.kernel a i/b)*v.val i
  have he : (∑ a, u.val a * ∑ i, A a i)^k =
      ∑ x : Fin k → L, ∏ j, (u.val (x j) * ∑ i, A (x j) i) := by
    rw [← Fintype.prod_sum (fun _ : Fin k => fun a => u.val a * ∑ i, A a i),
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply he.trans
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib,Fintype.prod_sum (fun j i => A (x j) i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  unfold A
  rw [Finset.prod_mul_distrib]
  ring

theorem interaction_bound (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (x y : Fin k → L) :
    |interaction M b x y| ≤ (1-d/b)^k := by
  have h (i) : |1-M.kernel (x i) (y i)/b| ≤ 1-d/b := by
    have hi := hw (x i) (y i)
    have hp := hd.trans_le (hi.1.trans hi.2)
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr hi.2))]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hi.1 hp.le) _
  rw [interaction,Finset.abs_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => abs_nonneg _) (fun i _ => h i)

end ReplicaMetric
end Visibility
