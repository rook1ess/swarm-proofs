module
public import Visibility.GroupsEstimate
public import Visibility.Decorated

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Exponential moments of functions of independent coordinates, and their use
against weights of the data. A weight of mass at least `exp (-η)` behaves like an
event of that probability, and it stays a weight after a conditional mean. -/

set_option linter.unusedSectionVars false

namespace Tails
open Real Function

section weights
variable {X : Type*} [Fintype X]

/-- Against a weight with values in the unit interval an exponential moment
bounds the mean. -/
theorem weighted (p : FiniteLaw X) {g f : X → ℝ} {N η u : ℝ}
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (ha : exp (-η) ≤ p.expect g)
    (hf : p.expect (fun x => exp (u*f x)) ≤ exp (N*u^2)) :
    u*p.expect (fun x => g x*f x) ≤ p.expect g*(N*u^2+η) := by
  let κ := N*u^2+η
  have h (x : X) : g x*(u*f x-κ) ≤ exp (-κ)*exp (u*f x)-g x := by
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (u*f x-κ)) (hg x).1
    have h₂ := mul_le_mul_of_nonneg_right (hg x).2 (exp_pos (u*f x-κ)).le
    rw [← exp_add,show -κ+u*f x = u*f x-κ by ring]
    linarith
  have h₁ := p.expect_mono h
  rw [expect_sub,expect_mul_left] at h₁
  have h₂ : p.expect (fun x => g x*(u*f x-κ)) =
      u*p.expect (fun x => g x*f x)-p.expect g*κ := by
    rw [← expect_mul_left,← expect_mul_right,← expect_sub]
    exact p.expect_congr fun x => by ring
  have h₃ : exp (-κ)*p.expect (fun x => exp (u*f x)) ≤ exp (-η) := by
    apply (mul_le_mul_of_nonneg_left hf (exp_pos _).le).trans_eq
    rw [← exp_add]
    congr 1
    unfold κ
    ring
  rw [h₂] at h₁
  change _ ≤ p.expect g*κ
  linarith

end weights

section coordinates
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] (p : I → FiniteLaw A)
  {f : (I → A) → ℝ} {D : I → ℝ} {u : ℝ} {c : I → ℝ}

/-- One coordinate at a time. -/
theorem product_exp (hc : ∀ g : (I → A) → ℝ, Osc g D → ∀ i x,
      (p i).expect (fun a => exp (u*(g (update x i a)-average p i g x))) ≤ exp (c i))
    (s : Finset I) (hf : Osc f D) (hs : OnCoords f s) :
    (pi p).expect (fun x => exp (u*(f x-(pi p).expect f))) ≤ exp (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have h (x : I → A) : f x-(pi p).expect f = 0 := by
      have he : f = fun _ => f x := funext fun y => hs y x (by simp)
      rw [he]
      simp
    simp [h]
  | @insert i s hi ih =>
    have h₁ := ih (osc_avg p i hf) (coords_avg p hs)
    rw [average_invariant] at h₁
    rw [Finset.sum_insert hi,exp_add,
      ← average_invariant p i (fun x => exp (u*(f x-(pi p).expect f)))]
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (exp_pos (c i)).le)
    rw [← expect_mul_left]
    apply expect_mono
    intro x
    have h (a : A) : exp (u*(f (update x i a)-(pi p).expect f)) =
        exp (u*(f (update x i a)-average p i f x))*exp (u*(average p i f x-(pi p).expect f)) := by
      rw [← exp_add]
      congr 1
      ring
    change (p i).expect (fun a => exp (u*(f (update x i a)-(pi p).expect f))) ≤ _
    simp only [h,expect_mul_right]
    exact mul_le_mul_of_nonneg_right (hc f hf i x) (exp_pos _).le

theorem average_near (hf : Osc f D) (i : I) (x : I → A) (a : A) :
    |f (update x i a)-average p i f x| ≤ D i := by
  unfold average
  rw [show f (update x i a)-(p i).expect (fun b => f (update x i b)) =
    (p i).expect fun b => f (update x i a)-f (update x i b) by rw [expect_sub,expect_const]]
  exact abs_expect_le _ fun b => hf x i a b

/-- Bounded oscillations. -/
theorem coarse_exp {d : ℝ} (hd : 0 < d) (hf : Osc f (fun _ => d)) (u : ℝ) :
    (pi p).expect (fun x => exp (u*(f x-(pi p).expect f))) ≤
      exp (Fintype.card I*(d^2/2)*u^2) := by
  have h := product_exp p (D := fun _ => d) (c := fun _ => u^2*d^2/2) (u := u)
    (fun g hg i x => Twin.centered_exp (p i) hd (average_near p hg i x)
      (by rw [expect_sub,expect_const]; exact sub_self _) u)
    Finset.univ hf (fun _ _ h => congrArg f (funext fun i => h i (Finset.mem_univ _)))
  apply h.trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  congr 1
  ring

theorem coin_exp {q d a b : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (hu : |u| * d ≤ 1) (h : |a-b| ≤ d) :
    q*exp (u*(a-(q*a+(1-q)*b)))+(1-q)*exp (u*(b-(q*a+(1-q)*b))) ≤ exp (q*d^2*u^2) := by
  let x := u*(a-b)
  have hx : |x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg u)).trans hu
  have e₁ : u*(a-(q*a+(1-q)*b)) = -(q*x)+x := by unfold x; ring
  have e₂ : u*(b-(q*a+(1-q)*b)) = -(q*x) := by unfold x; ring
  rw [e₁,e₂,exp_add]
  have h₁ := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hx)
  have h₂ : x^2 ≤ d^2*u^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at this
    unfold x
    nlinarith [sq_nonneg u]
  have h₃ : 1+q*(exp x-1) ≤ exp (q*(exp x-1)) := by
    linarith [add_one_le_exp (q*(exp x-1))]
  calc
    _ = exp (-(q*x))*(1+q*(exp x-1)) := by ring
    _ ≤ exp (-(q*x))*exp (q*(exp x-1)) := mul_le_mul_of_nonneg_left h₃ (exp_pos _).le
    _ = exp (q*(exp x-1-x)) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := by
      apply exp_le_exp.mpr
      nlinarith [hq.1,mul_le_mul_of_nonneg_left (h₁.trans h₂) hq.1]

/-- Rare coordinates only count with their probability. -/
theorem rare_exp {q : I → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) {F : (I → Bool) → ℝ} {d : ℝ}
    (hF : Osc F (fun _ => d)) (hu : |u| * d ≤ 1) :
    (pi fun i => coin (q i)).expect
      (fun x => exp (u*(F x-(pi fun i => coin (q i)).expect F))) ≤
      exp ((∑ i, q i)*d^2*u^2) := by
  have h := product_exp (fun i => coin (q i)) (D := fun _ => d) (c := fun i => q i*d^2*u^2)
    (u := u) (fun g hg i x => by
      unfold average
      rw [coin_mean (hq i),coin_mean (hq i)]
      exact coin_exp (hq i) hu (hg x i true false))
    Finset.univ hF (fun _ _ h => congrArg F (funext fun i => h i (Finset.mem_univ _)))
  apply h.trans_eq
  rw [Finset.sum_mul,Finset.sum_mul]

end coordinates

end Tails

namespace SBM
open Real Astra.Binary Function
variable {L : Type*} [Fintype L] (M : SBM L) {n : ℕ} {t b d : ℝ} {F : Sample n L → ℝ}

def expRate (t b d : ℝ) := t*b*d^2+(t*b*d+d)^2/2

/-- The exponential version of `SBM.joint_variance`. -/
theorem joint_exp (hn : 0 < (n:ℝ)) (s : Binary.Small (t/n) b) (hu : ∀ a c, M.kernel a c ≤ b)
    (hd : 0 < d) (hf : Changes F d) {u : ℝ} (h : |u| * d ≤ 1) :
    (M.joint n t).expect (fun z => exp (u*(F z-(M.joint n t).expect F))) ≤
      exp (n*expRate t b d*u^2) := by
  let m := fun x : Labels n L => (M.channel t x).expect fun g => F (x,g)
  have hm : (M.joint n t).expect F = (M.iid n).expect m := expect_bind _ _ _
  have ht : 0 < t := by
    have := mul_pos s.pos hn
    rwa [div_mul_cancel₀ _ hn.ne'] at this
  have hw : Binary.Bounded (M.weights n) b := fun x _ => ⟨M.positive _ _,hu _ _⟩
  have h₁ (x : Labels n L) : (M.channel t x).expect (fun g => exp (u*(F (x,g)-m x))) ≤
      exp (n*(t*b*d^2)*u^2) := by
    have hv (e : Edge n) := Set.Ioo_subset_Icc_self (valid s hw x e)
    have h₂ := Tails.rare_exp hv (hf.1 x) h
    unfold m
    rw [Model.channel_eq]
    apply h₂.trans
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ ∑ _e : Edge n, t/n*b := Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (hw x e).2 s.pos.le
      _ = Fintype.card (Edge n)*(t/n*b) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ (n:ℝ)^2*(t/n*b) := mul_le_mul_of_nonneg_right (edge_count n)
        (mul_nonneg s.pos.le s.hpos.le)
      _ = _ := by field_simp
  have h₃ := Tails.coarse_exp (fun _ : Fin n => M.prior)
    (by have := s.hpos; positivity : 0 < t*b*d+d) (M.label_change hn s hu hd.le hf) u
  rw [hm]
  change (M.joint n t).expect (fun z => exp (u*(F (z.1,z.2)-_))) ≤ _
  rw [Model.joint,expect_bind]
  have h₄ (x : Labels n L) : (M.channel t x).expect
      (fun g => exp (u*(F (x,g)-(M.iid n).expect m))) ≤
      exp (n*(t*b*d^2)*u^2)*exp (u*(m x-(M.iid n).expect m)) := by
    have he (g : Graph n) : exp (u*(F (x,g)-(M.iid n).expect m)) =
        exp (u*(F (x,g)-m x))*exp (u*(m x-(M.iid n).expect m)) := by
      rw [← exp_add]
      congr 1
      ring
    simp only [he,expect_mul_right]
    exact mul_le_mul_of_nonneg_right (h₁ x) (exp_pos _).le
  apply ((M.iid n).expect_mono h₄).trans
  rw [expect_mul_left]
  apply (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le).trans_eq
  rw [← exp_add,Fintype.card_fin]
  congr 1
  unfold expRate
  ring

end SBM
end Visibility
