module
public import Visibility.GroupsBundle
public import Visibility.GroupsChord

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Observations of one vertex that only depend on its class, as maps of the two
class posteriors of that vertex. -/

set_option linter.unusedSectionVars false

namespace Split
open SBM MarkFlow Twin Marks
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  {M : SBM L} {π : Grouping L C} {n : ℕ} {Y : Type*} [Fintype Y]

/-- The mean of a quantity of two messages after one observation drawn from the
first message. -/
def seen (H : Side C Y) (F : Msg C → Msg C → ℝ) (u v : Msg C) : ℝ :=
  ∑ y, H.weight y u*F (H.posterior y u) (H.posterior y v)

theorem seen_mono (H : Side C Y) {F G : Msg C → Msg C → ℝ} (h : ∀ u v, F u v ≤ G u v)
    (u v : Msg C) : seen H F u v ≤ seen H G u v :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _ _) (H.weight_pos _ _).le

section bridge
variable {W : Side L Y} {H : Side C Y} (h : ∀ a, W.kernel a = H.kernel (π.val a))
  (P Q : FiniteLaw (Labels n L)) (i : Fin n)

include h in
theorem class_output (y : Y) :
    (P.output (W.atLabel i).kernel).weight y = H.weight y (coarse π P i) := by
  change P.expect (fun x => (W.kernel (x i)).weight y) =
    ∑ c, (H.kernel c).weight y*P.expect (inClass π i c)
  simp only [← expect_mul_left,← expect_fintype_sum]
  refine expect_congr _ fun x => ?_
  rw [h]
  simp [inClass]

include h in
theorem class_posterior (y : Y) :
    coarse π (P.posterior (W.atLabel i).kernel y) i = H.posterior y (coarse π P i) := by
  apply Subtype.ext
  funext c
  have hp := (W.atLabel i).output_pos P y
  apply mul_left_cancel₀ hp.ne'
  change _*(P.posterior (W.atLabel i).kernel y).expect (inClass π i c) = _
  rw [weigh]
  have e := H.bayes y (coarse π P i) c
  rw [← class_output h P i y] at e
  rw [e]
  change _ = (H.kernel c).weight y*P.expect (inClass π i c)
  rw [← expect_mul_left]
  refine expect_congr _ fun x => ?_
  change inClass π i c x*(W.kernel (x i)).weight y = _
  rw [h]
  unfold inClass
  split
  · rename_i hx
    rw [hx]
    ring
  · simp

include h in
/-- A quantity of the class posteriors of one vertex. -/
theorem class_twin (F : Msg C → Msg C → ℝ) :
    twin (W.atLabel i).kernel (W.atLabel i).kernel (refAt π F i) P Q =
      seen H F (coarse π P i) (coarse π Q i) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [class_output h]
  congr 1
  change F _ _ = _
  rw [class_posterior h,class_posterior h]

include h in
theorem class_cost : markCost W i P Q =
    Pin.KL (H.prob (coarse π P i)) (H.prob (coarse π Q i)) := by
  have e (P : FiniteLaw (Labels n L)) :
      P.output (W.atLabel i).kernel = H.prob (coarse π P i) := by
    apply weights_ext
    intro y
    exact class_output h P i y
  unfold markCost Twin.cost
  rw [e,e]

end bridge

/-- The distance of two messages after an observation with comparable likelihoods. -/
theorem gap_posterior (H : Side C Y) (y : Y) (u v : Msg C) {m K : ℝ} (hm : 0 < m)
    (h₁ : ∀ c, m ≤ (H.kernel c).weight y) (h₂ : ∀ c, (H.kernel c).weight y ≤ K) :
    H.weight y u*gapSq (H.posterior y u) (H.posterior y v) ≤
      2*(1+Fintype.card C)*(K^2/m)*gapSq u v := by
  have hu := H.weight_pos y u
  have hv := H.weight_pos y v
  have hK : 0 ≤ K := (hm.le.trans (h₁ (Classical.arbitrary C))).trans (h₂ _)
  let g := gapSq u v
  have hg : 0 ≤ g := gapSq_nonneg u v
  have low : m ≤ H.weight y u := by
    have := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (h₁ c) (u.property.1 c)
    rwa [← Finset.mul_sum,u.property.2,mul_one] at this
  have hs : (H.weight y v-H.weight y u)^2 ≤ K^2*Fintype.card C*g := by
    have e : H.weight y v-H.weight y u = ∑ c, (v.val c-u.val c)*(H.kernel c).weight y := by
      unfold Side.weight linearTest
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h₃ : ∑ c, (H.kernel c).weight y^2 ≤ Fintype.card C*K^2 := by
      refine (Finset.sum_le_sum fun c _ =>
        pow_le_pow_left₀ (hm.le.trans (h₁ c)) (h₂ c) 2).trans_eq ?_
      simp
    have h₄ : ∑ c, (v.val c-u.val c)^2 = g := Finset.sum_congr rfl fun c _ => by ring
    rw [h₄]
    exact (mul_le_mul_of_nonneg_left h₃ hg).trans_eq (by ring)
  have hc (c : C) : ((H.posterior y u).val c-(H.posterior y v).val c)^2 ≤
      (2*K^2*(u.val c-v.val c)^2+2*(K^2*Fintype.card C*g)*(H.posterior y v).val c)/
        H.weight y u^2 := by
    have b₁ := H.bayes y u c
    have b₂ := H.bayes y v c
    have e : (H.posterior y u).val c-(H.posterior y v).val c =
        ((H.kernel c).weight y*(u.val c-v.val c)+
          (H.posterior y v).val c*(H.weight y v-H.weight y u))/H.weight y u := by
      rw [eq_div_iff hu.ne']
      linear_combination b₁-b₂
    rw [e,div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have p₀ := (H.posterior y v).property.1 c
    have p₁ : (H.posterior y v).val c ≤ 1 :=
      (Finset.single_le_sum (fun e _ => (H.posterior y v).property.1 e)
        (Finset.mem_univ c)).trans_eq (H.posterior y v).property.2
    have k₁ : (H.kernel c).weight y^2 ≤ K^2 := pow_le_pow_left₀ (hm.le.trans (h₁ c)) (h₂ c) 2
    have k₂ := mul_le_mul_of_nonneg_right k₁ (sq_nonneg (u.val c-v.val c))
    have k₃ : (H.posterior y v).val c^2 ≤ (H.posterior y v).val c := by nlinarith
    have k₄ := mul_le_mul k₃ hs (sq_nonneg _) p₀
    nlinarith [sq_nonneg ((H.kernel c).weight y*(u.val c-v.val c)-
      (H.posterior y v).val c*(H.weight y v-H.weight y u))]
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hc c
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    (H.posterior y v).property.2] at hsum
  have h₅ := mul_le_mul_of_nonneg_left hsum hu.le
  refine h₅.trans ?_
  have e₁ : H.weight y u*((2*K^2*(∑ c, (u.val c-v.val c)^2)+2*(K^2*Fintype.card C*g)*1)/
      H.weight y u^2) = 2*(1+Fintype.card C)*(K^2/H.weight y u)*g := by
    change H.weight y u*((2*K^2*g+2*(K^2*Fintype.card C*g)*1)/H.weight y u^2) = _
    field_simp
  rw [e₁]
  refine mul_le_mul_of_nonneg_right ?_ hg
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg K) hm low) (by positivity)

end Split
end Visibility
