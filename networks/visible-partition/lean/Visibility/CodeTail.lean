module
public import Visibility.CodeAverage
public import Visibility.GatedTest

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoFinest
variable {X : Type*} [Fintype X] (Q : FiniteLaw X) {f : Code → X → ℝ}
    {B D : ℝ} {k : ℕ} {x : Code}

theorem bounded_hull (hB : 0 ≤ B)
    (hd : ∀ x, dot Q (f x) (f x) ≤ D)
    (hc : ∀ x y k, diverge x y k → dot Q (f x) (f y) ≤ B*9^k)
    (k : ℕ) (x : Code) (m : ℕ) :
    ∃ g, withinHull Q f k x g ∧ dot Q g g ≤ 3*B*9^k + D/16^m := by
  induction m generalizing k x with
  | zero =>
    refine ⟨f x,fun a C h => h x (cylinder_self k x),?_⟩
    rw [pow_zero,div_one]
    exact le_add_of_nonneg_of_le (by positivity) (hd x)
  | succ m ih =>
    choose g hg he using fun d => ih (k+1) (subcode k x d)
    refine ⟨combine g,combine_hull Q hg,?_⟩
    have hh := combine_bound Q (show 0 ≤ B*9^k by positivity) g he
      (fun _ _ h => hull_cross Q (fun i j => hc i j k) hg h)
    apply hh.trans
    rw [pow_succ,pow_succ]
    rw [div_mul_eq_div_div]
    linarith only [show 0 ≤ B*9^k by positivity]

theorem lower_mass {A : X → Prop} {g : X → ℝ}
    (h : ∀ y ∈ cylinder k x, 1/4 ≤ dot Q (f y) (hit A))
    (hg : withinHull Q f k x g) :
    1/16 ≤ dot Q g g * prob Q A := by
  have hneg (u : X → ℝ) : dot Q u (fun i => -hit A i) = -dot Q u (hit A) := by
    simp only [dot,mul_neg,expect_neg]
  have he := hg (fun i => -hit A i) (-(1/4)) (fun y hy => by
    rw [hneg]; exact neg_le_neg (h y hy))
  rw [hneg,neg_le_neg_iff] at he
  have ht := Q.expect_mul_sq_le g (hit A)
  have hs (i) : hit A i ^ 2 = hit A i := by by_cases h' : A i <;> simp [hit,h']
  simp only [hs] at ht
  rw [show (fun x => g x ^ 2) = (fun x => g x*g x) from funext fun _ => sq _] at ht
  change dot Q g (hit A)^2 ≤ dot Q g g * prob Q A at ht
  exact (show 1/16 ≤ dot Q g (hit A)^2 by nlinarith).trans ht

/-- No uniform-in-n diagonal estimate is necessary, since the number
of averaging levels at each finite n is free. -/
theorem no_rare (hB : 0 ≤ B) (hd : ∀ x, dot Q (f x) (f x) ≤ D)
    (hc : ∀ x y k, diverge x y k → dot Q (f x) (f y) ≤ B*9^k)
    {A : X → Prop} (h : ∀ y ∈ cylinder k x, 1/4 ≤ dot Q (f y) (hit A)) :
    1/16 ≤ (3*B*9^k+1)*prob Q A := by
  obtain ⟨m,hm⟩ := (pow_unbounded_of_one_lt D (by norm_num : (1:ℝ)<16))
  obtain ⟨g,hg,he⟩ := bounded_hull Q hB hd hc k x m
  have hu : D/16^m ≤ 1 := (div_le_one (by positivity)).mpr hm.le
  exact (lower_mass Q h hg).trans
    (mul_le_mul_of_nonneg_right (he.trans (add_le_add le_rfl hu)) (prob_nonneg _ _))

def MixedBound (P : Code → GraphLaw) (R : GraphLaw) (ε : ℝ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
    ∃ (f : Code → Graph n → ℝ) (D : ℝ),
      (∀ x, dot (R n) (f x) (f x) ≤ D) ∧
      (∀ x y k, diverge x y k → dot (R n) (f x) (f y) ≤ B*9^k) ∧
      ∀ x (A : Graph n → Prop), 1-ε ≤ prob (P x n) A → 1/4 ≤ dot (R n) (f x) (hit A)

theorem mixed_obstruction {P : Code → GraphLaw} {R : GraphLaw} {ε : ℝ}
    (h : MixedBound P R ε) : ¬ UniformDetection P R ε := by
  obtain ⟨B,hB,hh⟩ := h
  rintro ⟨A,ha,U,hu,hU,N,hN⟩
  obtain ⟨k,x,hx⟩ := cylinder_inside hu hU
  have ht := Tendsto.const_mul (3*B*9^k+1) ha
  rw [mul_zero] at ht
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_ge_atTop N).and
    (hh.and (ht.eventually_lt_const (by norm_num : (0:ℝ)<1/16)))).exists
  obtain ⟨f,D,hd,hc,he⟩ := h₁
  exact h₂.not_ge (no_rare (R n) hB hd hc (k := k) (x := x)
    (fun y hy => he y (A n) (hN y (hx hy) n hn)))

end NoFinest
end Visibility
