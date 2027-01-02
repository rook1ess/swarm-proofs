module

public import Astra.ProxyContinuity

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary

theorem product_gap {a b x y d e : ℝ} (ha : |a| ≤ d) (hy : |y| ≤ e) :
    |a*x-b*y| ≤ d* |x-y| + e* |a-b| := by
  rw [show a*x-b*y=a*(x-y)+y*(a-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hy (abs_nonneg _))

namespace Sym
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {n : ℕ} [NeZero n] {k : ℕ} {f : Msg L → ℝ} (P : RootPlan L) {t : ℝ}
    (s : Small (t/n) S.upper) (hf : SampleTest k f)

def proxyMean (P : RootPlan L) (t : ℝ) (f : Msg L → ℝ) (p : FiniteLaw (Labels n L)) :=
  P.flags.expect fun j => S.rootValue (P.read j).send t f p

def cavityTest (P : RootPlan L) (t : ℝ) (f : Msg L → ℝ) (p : FiniteLaw (Labels n L)) :=
  evalLaw (empirical p) f - S.proxyMean P t f p

def centeredProxy (P : RootPlan L) (t : ℝ) (f : Msg L → ℝ) (j : P.I)
    (p : FiniteLaw (Labels n L)) :=
  S.cavityTest P t f p*(S.rootValue (P.read j).send t f p-S.proxyMean P t f p)

def cavityLip (t : ℝ) := 8*(1+S.proxyLip t)
omit [DecidableEq L] in
include s in
theorem cavityLip_pos : 0 < S.cavityLip t := by
  have := S.proxyLip_pos s
  unfold cavityLip; positivity

omit [NeZero n] in
include hf in
theorem proxy_bound (t : ℝ) (p : FiniteLaw (Labels n L)) :
    |S.proxyMean P t f p| ≤ 1 :=
  abs_expect_le _ fun j => S.rootValue_bound (P.read j).send p t hf

include s hf in
theorem proxy_lip : SiteLip (S.proxyMean (n := n) P t f) (((k:ℝ)+1)*S.proxyLip t) := by
  intro p q
  rw [proxyMean,proxyMean,← expect_sub]
  exact abs_expect_le _ fun j => S.rootValue_lip s (P.read j).send hf p q

include hf in
theorem cavity_bound (t : ℝ) (p : FiniteLaw (Labels n L)) :
    |S.cavityTest P t f p| ≤ 2 := by
  have he : |evalLaw (empirical p) f| ≤ 1 := by
    rw [evalLaw,empirical_int]
    exact abs_expect_le _ fun _ => hf.bound _
  exact (abs_sub _ _).trans (by linarith [S.proxy_bound P hf t p])

include s hf in
theorem cavity_lip :
    SiteLip (S.cavityTest (n := n) P t f) (((k:ℝ)+1)*(1+S.proxyLip t)) := by
  intro p q
  rw [cavityTest,cavityTest,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  apply (add_le_add (site_gap_test p q hf) (S.proxy_lip P s hf p q)).trans
  linarith [sitesGap_nonneg p q]

include s hf in
theorem centered_lip (j : P.I) :
    SiteLip (S.centeredProxy (n := n) P t f j) (((k:ℝ)+1)*S.cavityLip t) := by
  intro p q
  have hh : |S.rootValue (P.read j).send t f q-S.proxyMean P t f q| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [S.rootValue_bound (P.read j).send q t hf,S.proxy_bound P hf t q])
  apply (product_gap (S.cavity_bound P hf t p) hh).trans
  rw [sub_sub_sub_comm (S.rootValue _ _ _ _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (S.rootValue_lip s (P.read j).send hf p q) (S.proxy_lip P s hf p q))) (by norm_num))
    (mul_le_mul_of_nonneg_left (S.cavity_lip P s hf p q) (by norm_num))).trans
  unfold cavityLip
  have hn := sitesGap_nonneg p q
  have hp := S.proxyLip_pos s
  nlinarith only [mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (mul_nonneg hn (show 0 ≤ 6+2*S.proxyLip t by positivity))]

theorem centered_zero (t : ℝ) (f : Msg L → ℝ) (p : FiniteLaw (Labels n L)) :
    P.flags.expect (fun j => S.centeredProxy P t f j p) = 0 := by
  simp only [centeredProxy,expect_mul_left,expect_sub,expect_const,proxyMean,sub_self,mul_zero]

end Sym
end Astra
