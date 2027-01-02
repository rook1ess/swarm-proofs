module
public import Visibility.TransferKL
public import Visibility.Mixture

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
open Real
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] {B : ℝ}

theorem kl_common (P : FiniteLaw X) {K H : X → FiniteLaw Y}
    (hk : ∀ x y, 0 < (K x).weight y) (hh : ∀ x y, 0 < (H x).weight y)
    (h : ∀ x, KL (K x) (H x) ≤ B) :
    KL (P.output K) (P.output H) ≤ B := by
  let f := fun y => log ((P.output K).weight y / (P.output H).weight y)
  have hp (y) : 0 < (P.output K).weight y := expect_pos _ fun x => hk x y
  have hq (y) : 0 < (P.output H).weight y := expect_pos _ fun x => hh x y
  have he : (P.output H).expect (fun y => exp (f y)) = 1 := by
    simp only [expect,f,exp_log (div_pos (hp _) (hq _)),mul_div_cancel₀ _ (hq _).ne']
    exact (P.output K).total
  rw [output_expect] at he
  have ha (x) : (K x).expect f ≤ B + (H x).expect (fun y => exp (f y)) - 1 :=
    (variational_kl (hk x) (hh x) f).trans (by linarith only [h x])
  change (P.output K).expect f ≤ _
  rw [output_expect]
  apply (P.expect_mono ha).trans
  rw [expect_sub,expect_add,expect_const,expect_const,he,add_sub_cancel_right]

theorem kl_density {P Q : FiniteLaw Y} (hP : ∀ y, 0 < P.weight y)
    (hQ : ∀ y, 0 < Q.weight y) {r : Y → ℝ}
    (he : ∀ y, P.weight y = Q.weight y * r y)
    (hs : Q.expect (fun y => r y ^ 2) ≤ exp B) :
    KL P Q ≤ B := by
  have hr (y) : P.weight y / Q.weight y = r y := by
    rw [he,mul_div_cancel_left₀ _ (hQ _).ne']
  have hh : P.expect (fun y => P.weight y / Q.weight y) = Q.expect (fun y => r y^2) := by
    simp only [hr]
    simp only [expect,he,sq,mul_assoc]
  apply (NoiseFloor.mean_log P _ (fun y => div_pos (hP y) (hQ y))).trans
  apply exp_le_exp.mp
  rw [exp_log (P.expect_pos fun y => div_pos (hP y) (hQ y)),hh]
  exact hs

theorem kl_bernoulli_mixture (m : FiniteLaw X) {p : I → ℝ} {q : X → I → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) (hq : ∀ x i, q x i ∈ Set.Ioo (0:ℝ) 1)
    (hs : (toss p).expect (fun y => (density m p q y)^2) ≤ exp B) :
    KL (mix m q) (toss p) ≤ B := by
  have hu (x) (y) : 0 < (toss (q x)).weight y := by
    apply Finset.prod_pos
    intro i _
    cases y i <;> simp [coin,clip_eq (hq x i).1.le (hq x i).2.le,(hq x i).1,(hq x i).2]
  apply kl_density (fun y => expect_pos _ (fun x => hu x y)) _
    (mix_density m hp (fun x i => Set.Ioo_subset_Icc_self (hq x i))) hs
  intro y
  apply Finset.prod_pos
  intro i _
  cases y i <;> simp [coin,clip_eq (hp i).1.le (hp i).2.le,(hp i).1,(hp i).2]

end Pin
end Visibility
