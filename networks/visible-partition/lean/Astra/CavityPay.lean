module

public import Astra.CavityTest

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Binary Signal

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {n : ℕ} [NeZero n] {k : ℕ} {f : Msg L → ℝ} (P : RootPlan L) {t : ℝ}
    (s : Small (t/n) S.upper) (hf : SampleTest k f)

def rootError (t : ℝ) (f : Msg L → ℝ) (i : Fin n) (p : FiniteLaw (Labels n L)) :=
  S.cavityTest P t f p*(f (siteBelief p i)-S.proxyMean P t f p)

def frozen (t : ℝ) (f : Msg L → ℝ) (i : Fin n) (p q : FiniteLaw (Labels n L)) :=
  S.cavityTest P t f p*(f (siteBelief q i)-S.proxyMean P t f p)

include s hf in
theorem freeze (i : Fin n) (p q : FiniteLaw (Labels n L)) :
    |S.rootError P t f i q-S.frozen P t f i p q| ≤
    ((k:ℝ)+1)*S.cavityLip t*sitesGap p q := by
  have hb : |f (siteBelief q i)-S.proxyMean P t f p| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hf.bound (siteBelief q i),S.proxy_bound P hf t p])
  apply (product_gap (S.cavity_bound P hf t q) hb).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm (S.cavityTest _ _ _ _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (S.proxy_lip P s hf p q) (by norm_num))
    (mul_le_mul_of_nonneg_left (S.cavity_lip P s hf p q) (by norm_num))).trans
  have hn := sitesGap_nonneg p q
  have hp := S.proxyLip_pos s
  unfold cavityLip
  nlinarith only [mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity)
    (mul_nonneg hn (show 0 ≤ 6+4*S.proxyLip t by positivity))]

def starFactor (t : ℝ) :=
  (S.cavityLip t/S.r+6)*Real.sqrt (momentCost (S.maxCoef t) S.upper)

include s hf in
theorem fresh_error (i : Fin n) (j : P.I) (p : FiniteLaw (Labels n L)) (hp : FreeAt i p) :
    |p.after (S.freshStar i (P.read j).send t) (S.rootError P t f i) -
      S.centeredProxy P t f j p| ≤
      ((k:ℝ)+1)*(2*S.cavityLip t/n+S.starFactor t*S.decorrelation p) := by
  let H := (P.read j).send
  let R := S.freshStar i H t
  let a := ((k:ℝ)+1)*S.cavityLip t
  have ha : 0 ≤ a := mul_nonneg (by positivity) (S.cavityLip_pos s).le
  have h₁ : |p.after R (S.rootError P t f i)-p.after R (S.frozen P t f i p)| ≤
      a*(2/n+S.starDeviation p t/S.r) := by
    rw [← after_sub]
    apply (abs_expect_dom _ fun _ => S.freeze P s hf i p _).trans
    rw [expect_mul_left]
    exact mul_le_mul_of_nonneg_left (S.fresh_move i p s H hp) ha
  have h₂ : |p.after R (S.frozen P t f i p)-S.centeredProxy P t f j p| ≤
      2*(3*((k:ℝ)+1)*S.starDeviation p t) := by
    unfold frozen
    simp only [after_mul,after_sub,after_const,centeredProxy,rootValue]
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul]
    exact mul_le_mul (S.cavity_bound P hf t _) (S.fresh_pay i p s H hp hf) (abs_nonneg _)
      (by norm_num)
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add h₁ h₂).trans_eq
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht := (div_pos_iff_of_pos_right hn).mp s.pos
  have hm : 0 ≤ S.maxCoef t :=
    div_nonneg (mul_nonneg (by positivity) (qpos L).le) S.lower_pos.le
  unfold a starFactor starDeviation decorrelation
  rw [Real.sqrt_mul (momentCost_pos hm _).le]
  ring

theorem root_square (t : ℝ) (f : Msg L → ℝ) (p : FiniteLaw (Labels n L)) :
    S.cavityTest P t f p^2 = (uniform (Fin n)).expect fun i => S.rootError P t f i p := by
  simp only [rootError,expect_mul_left,expect_sub,expect_const,cavityTest,evalLaw,empirical_int,sq]

end Astra.Sym
