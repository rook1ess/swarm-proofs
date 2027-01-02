module

public import Astra.PointLaw

@[expose] public section
noncomputable section
namespace Astra.Comp.Side
open Grid Supply Binary Filter Topology

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
    {n : ℕ} [NeZero n] {t M C R ε : ℝ} (a : Side) (x : State S n)
    (s : Small (t/n) S.upper) (hx : Constructed x) (hn : 2 ≤ n)
    (hc : S.MarkedEstimate M C)

def height (a : Side) (x : State S n) (s : Small (t/n) S.upper) (i : ℕ) :=
  S.Hamiltonian (a.point x s i)

theorem height_between (ht : 0 ≤ t) {i j : ℕ} (h : i ≤ j) :
    a.height x s i ≤ a.height x s j ∧
    a.height x s j-a.height x s i ≤ a.gradient x s j-a.gradient x s i :=
  ⟨S.H_inc (x := ⟨_,a.point_mean x s i⟩) (y := ⟨_,a.point_mean x s j⟩)
    (a.point_order x s ht h),S.H_order (a.point_mean x s i) (a.point_mean x s j)
    (a.point_order x s ht h)⟩

include hx in
theorem point_bill (hR : R^2 = n) {i j k : ℕ} (hi : i ∈ Set.Icc j (j+1))
    (hk : 0 < k) (hj : k+1 ≤ j) (h : Fits M t (x.supply.noise n i)) :
    a.expense x s i ≤ Width.cost R (S.varianceCost M) k (a.gradient x s) j := by
  cases a with
  | graph =>
    have hg : graph.gradient x s = S.noiseSlope x.signal s :=
      funext fun i => (S.noise_exact x.signal s i).symm
    rw [hg]
    exact S.graph_risk_bill x s hx hR hi hk hj h
  | field =>
    exact Width.bill_nonneg R (S.varianceCost_pos h.pos.le).le k
      ((field.curve x s h.time).span_pos _ _)

include hx hn hc in
theorem point_residual (i : ℕ) (h : Fits M t (x.supply.noise n i)) :
    S.TestedBound (S.readError M (Supply.raw h) (a.point x s i))
      (C*Real.sqrt (a.expense x s i)) S.testBase := by
  cases a with
  | graph =>
    have hh := S.worst_lower x s i
    exact (hc x hx hn s i h _ hh.1 hh.2).2
  | field =>
    rw [expense,Real.sqrt_zero,mul_zero]
    exact S.exact_star h

include hx hn hc in
theorem point_upper (ht : 0 < t) (hε : 0 < ε) (i : ℕ)
    (h : Fits M t (x.supply.noise n i)) :
    ∀ᶠ u in 𝓝[<] t, a.line x t i-a.line x u i ≤
      n*(t-u)*(a.height x s i + C*a.expense x s i + ε) := by
  have hh : ∀ᶠ u in 𝓝[<] t, a.raw x t i-a.raw x u i ≤
      (t-u)*(a.height x s i + C*a.expense x s i + ε) := by
    cases a with
    | graph =>
      have hz := S.worst_lower x s i
      have he := (abs_le.mp (hc x hx hn s i h _ hz.1 hz.2).1).2
      apply upper_left (S.enrich_deriv (S.padded x.signal i) s)
      change _ < S.Hamiltonian (S.windowLaw x.signal s i)+C*S.risk x s i (S.worstVar x s i)+ε
      linarith only [he,hε]
    | field =>
      filter_upwards [(lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin] with u hu hv
      rw [expense,mul_zero,add_zero]
      exact (S.time_bounds (x.supply.noise n i) hu.le (le_of_lt hv)).2.2.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (sub_nonneg.mpr (le_of_lt hv)))
  filter_upwards [hh] with u hu
  rw [line,line,← mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

include hx hn hc in
theorem point_lower (ht : 0 < t) (hε : 0 < ε) (i : ℕ) (hi : 1 ≤ i)
    (h : Fits M t (x.supply.noise n i)) :
    ∀ᶠ u in 𝓝[<] t, n*(t-u)*(a.height x s (i-1) - C*a.expense x s i - ε) ≤
      a.line x t i-a.line x u i := by
  have hh : ∀ᶠ u in 𝓝[<] t, (t-u)*(a.height x s (i-1) - C*a.expense x s i - ε) ≤
      a.raw x t i-a.raw x u i := by
    cases a with
    | graph =>
      have hz := S.worst_lower x s i
      have he := (abs_le.mp (hc x hx hn s i h _ hz.1 hz.2).1).1
      apply lower_left (S.enrich_deriv (S.padded x.signal i) s)
      have ho := (graph.height_between x s ht.le (Nat.sub_le i 1)).1
      change _ ≤ S.Hamiltonian (S.windowLaw x.signal s i) at ho
      change _ - C*S.risk x s i (S.worstVar x s i) - ε < _
      linarith only [he,hε,ho]
    | field =>
      have hp := sub_lt_self t (unitRate_pos n)
      filter_upwards [(lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
        (lt_mem_nhds hp).filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with u hu hh hv
      have he := S.dominate_time hu.le ht.le (by linarith : t ≤ u+unitRate n) x.supply (i-1)
      rw [Nat.sub_add_cancel hi] at he
      rw [expense,mul_zero,sub_zero]
      apply le_trans _ (S.time_bounds (x.supply.noise n i) hu.le (le_of_lt hv)).2.1
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ hε.le).trans (S.H_inc he))
        (sub_nonneg.mpr (le_of_lt hv))
  filter_upwards [hh] with u hu
  rw [line,line,← mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

end Astra.Comp.Side
