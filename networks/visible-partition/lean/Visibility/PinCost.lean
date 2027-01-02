module
public import Visibility.ConditionOrder
public import Visibility.BernoulliRate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X Y A I : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype I]

def KL (q r : FiniteLaw Y) := q.expect fun y => Real.log (q.weight y / r.weight y)

theorem kl_nonneg {q r : FiniteLaw Y} (hq : ∀ y, 0 < q.weight y) (hr : ∀ y, 0 < r.weight y) :
    0 ≤ KL q r := by
  have h (y : Y) : q.weight y - r.weight y ≤ q.weight y * Real.log (q.weight y / r.weight y) := by
    have e := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos (hq y) (hr y))) (hq y).le
    rw [inv_div,mul_sub,mul_one,mul_div_cancel₀ _ (hq y).ne'] at e
    exact e
  have he := Finset.sum_le_sum (s := Finset.univ) fun y _ => h y
  rw [Finset.sum_sub_distrib,q.total,r.total,sub_self] at he
  exact he

theorem mix_increment (p : FiniteLaw A) (q : A → FiniteLaw Y) (r : FiniteLaw Y)
    (hq : ∀ a y, 0 < (q a).weight y) (hr : ∀ y, 0 < r.weight y) :
    p.expect (fun a => KL (q a) r) - KL (p.output q) r =
      p.expect fun a => KL (q a) (p.output q) := by
  have h (y) : 0 < (p.output q).weight y := expect_pos _ fun i => hq i _
  unfold KL
  rw [output_expect,← expect_sub]
  refine expect_congr _ fun a => ?_
  rw [← expect_sub]
  refine expect_congr _ fun y => ?_
  rw [Real.log_div (hq _ _).ne' (hr _).ne',Real.log_div (h _).ne' (hr _).ne',
    Real.log_div (hq _ _).ne' (h _).ne']
  ring

theorem mix_bound (p : FiniteLaw A) (q : A → FiniteLaw Y) (r : FiniteLaw Y)
    (hq : ∀ a y, 0 < (q a).weight y) (hr : ∀ y, 0 < r.weight y) :
    p.expect (fun a => KL (q a) r) - KL (p.output q) r ∈
      Set.Icc (0:ℝ) (Fintype.card A) := by
  rw [mix_increment _ _ _ hq hr]
  have h (y) : 0 < (p.output q).weight y := expect_pos _ fun i => hq i _
  refine ⟨expect_nonneg _ fun a => kl_nonneg (hq a) h,?_⟩
  have hb (a) : p.weight a * KL (q a) (p.output q) ≤ 1 := by
    rw [KL,← expect_mul_left]
    apply le_trans _ ((q a).expect_const _).le
    apply expect_mono
    intro y
    have hp : p.weight a * (q a).weight y ≤ (p.output q).weight y :=
      Finset.single_le_sum (f := fun b => p.weight b * (q b).weight y)
        (fun i _ => mul_nonneg (p.nonneg _) ((q i).nonneg _)) (Finset.mem_univ _)
    have he := (div_le_one (h y)).mpr hp
    rw [mul_div_assoc] at he
    have hlo := Real.log_le_sub_one_of_pos (div_pos (hq a y) (h y))
    exact (mul_le_mul_of_nonneg_left (hlo.trans (sub_le_self _ zero_le_one)) (p.nonneg _)).trans he
  exact (Finset.sum_le_sum (s := Finset.univ) fun a _ => hb a).trans_eq (by simp)

variable (K : X → FiniteLaw Y) (r : FiniteLaw Y) (P : FiniteLaw X)

def price : Eval X := fun Q => KL (Q.output K) r

theorem price_step (R : X → FiniteLaw A) (hk : ∀ x y, 0 < (K x).weight y)
    (hr : ∀ y, 0 < r.weight y) :
    condition R (price K r) P - price K r P ∈ Set.Icc (0:ℝ) (Fintype.card A) := by
  let q := fun a => (P.posterior R a).output K
  have he : (P.output R).output q = P.output K := by
    have ext {u v : FiniteLaw Y} (e : u.weight = v.weight) : u = v := by
      cases u; cases v; cases e; rfl
    apply ext
    funext y
    exact P.replica_marginal R (fun x => (K x).weight y)
  have hb := mix_bound (P.output R) q r
    (fun a y => (P.posterior R a).expect_pos fun x => hk x y) hr
  rw [he] at hb
  exact hb

variable [DecidableEq A] (p : FiniteLaw I) (V : I → X → A)

theorem step_cost (hk : ∀ x y, 0 < (K x).weight y) (hr : ∀ y, 0 < r.weight y) (k : ℕ) :
    steps p V k (price K r) P - price K r P ∈ Set.Icc (0:ℝ) ((k:ℝ)*Fintype.card A) := by
  induction k with
  | zero =>
    change price K r P - price K r P ∈ _
    simp
  | succ k ih =>
    have h (Q : FiniteLaw X) : next p V (price K r) Q - price K r Q ∈
        Set.Icc (0:ℝ) (Fintype.card A) := by
      have hi (i) := price_step K r Q (reveal (V i)) hk hr
      have h₁ := p.expect_mono fun i => (hi i).1
      have h₂ := p.expect_mono fun i => (hi i).2
      simp only [expect_sub,expect_const] at h₁ h₂
      exact ⟨h₁,h₂⟩
    have h₁ := step_le p V (F := fun _ => (0:ℝ))
      (G := fun Q => next p V (price K r) Q - price K r Q) (fun Q => (h Q).1) k P
    have h₂ := step_le p V (F := fun Q => next p V (price K r) Q - price K r Q)
      (G := fun _ => (Fintype.card A:ℝ)) (fun Q => (h Q).2) k P
    rw [step_sub,step_const,← last] at h₁ h₂
    rw [Nat.cast_succ]
    constructor <;> linarith [ih.1,ih.2]

theorem cost (hk : ∀ x y, 0 < (K x).weight y) (hr : ∀ y, 0 < r.weight y)
    {m : ℕ} (hm : 0 < m) :
    randomPins p V m (price K r) P - price K r P ∈ Set.Icc (0:ℝ) ((m:ℝ)*Fintype.card A) := by
  have hv (k : ℕ) (hk' : k ∈ Finset.range m) :
      steps p V k (price K r) P - price K r P ∈ Set.Icc (0:ℝ) ((m:ℝ)*Fintype.card A) := by
    have he := step_cost K r P p V hk hr k
    exact ⟨he.1, he.2.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_range.mp hk').le) (Nat.cast_nonneg _))⟩
  have hl := Finset.sum_le_sum fun k hk' => (hv k hk').1
  have hu := Finset.sum_le_sum fun k hk' => (hv k hk').2
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_sub_distrib] at hl hu
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hm
  rw [randomPins,Set.mem_Icc,sub_nonneg,le_div_iff₀ hp,sub_le_iff_le_add,div_le_iff₀ hp]
  constructor <;> linarith

end Pin
end Visibility
