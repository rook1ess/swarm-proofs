module
public import Visibility.GroupsSeen

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Seeing a handful of marks does not enlarge the mean squared distance of two
messages by more than a constant, whatever the marks are and however many of
them may be shown. -/

set_option linter.unusedSectionVars false

namespace Marks
open Real Split
variable {C Z : Type*} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype Z] {N : SBM C} {d b τ : ℝ}

theorem exp_partial {t : ℝ} (ht : 0 ≤ t) (K : Finset ℕ) :
    ∑ k ∈ K, t^k/k.factorial ≤ exp t := by
  have h := (pois_total t).summable.sum_le_tsum K fun k _ => pois_nonneg ht k
  rw [(pois_total t).tsum_eq] at h
  have e : ∑ k ∈ K, pois t k = exp (-t)*∑ k ∈ K, t^k/k.factorial := by
    rw [Finset.mul_sum]
    rfl
  rw [e] at h
  have h₁ := mul_le_mul_of_nonneg_left h (exp_pos t).le
  rwa [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul,mul_one] at h₁

/-- The mass of the sizes outside `K`, without the factor for no marks at all. -/
def beyond (K : Finset ℕ) (x : ℝ) : ℝ := ∑' k : ℕ, if k ∈ K then 0 else x^k/k.factorial

theorem series_summable (x : ℝ) : Summable fun k : ℕ => x^k/k.factorial :=
  Real.summable_pow_div_factorial x

theorem beyond_summable (K : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable fun k : ℕ => if k ∈ K then 0 else x^k/(k.factorial:ℝ) := by
  refine (series_summable x).of_nonneg_of_le (fun k => ?_) fun k => ?_
  · split <;> positivity
  · split
    · positivity
    · exact le_rfl

theorem beyond_mono (K : Finset ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    beyond K x ≤ beyond K y :=
  (beyond_summable K hx).tsum_le_tsum (fun k => by
    split
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h k) (by positivity))
      (beyond_summable K (hx.trans h))

theorem beyond_le (K : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) : beyond K x ≤ exp x := by
  have h := (beyond_summable K hx).tsum_le_tsum (fun k => by
    split
    · positivity
    · exact le_rfl) (series_summable x)
  refine h.trans_eq ?_
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

theorem beyond_pos (K : Finset ℕ) {x : ℝ} (hx : 0 < x) : 0 < beyond K x := by
  obtain ⟨m,hm⟩ := Infinite.exists_notMem_finset K
  refine (beyond_summable K hx.le).tsum_pos (fun k => ?_) m ?_
  · split <;> positivity
  · rw [ite_eq_right hm]
    positivity

theorem none_chance (K : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1-∑ k ∈ K, pois x k = exp (-x)*beyond K x := by
  have h₁ : ∑ k ∈ K, pois x k+∑' k : ℕ, (if k ∈ K then 0 else pois x k) = 1 := by
    rw [← (pois_total x).tsum_eq]
    have hs := (pois_total x).summable
    have e₁ : ∑ k ∈ K, pois x k = ∑' k : ℕ, if k ∈ K then pois x k else 0 := by
      rw [tsum_eq_sum (s := K) fun k hk => ite_eq_right hk]
      exact Finset.sum_congr rfl fun k hk => (ite_eq_left hk).symm
    have s₁ : Summable fun k : ℕ => if k ∈ K then pois x k else 0 :=
      hs.of_nonneg_of_le (fun k => by split; exacts [pois_nonneg hx k,le_rfl])
        fun k => by split; exacts [le_rfl,pois_nonneg hx k]
    have s₂ : Summable fun k : ℕ => if k ∈ K then 0 else pois x k :=
      hs.of_nonneg_of_le (fun k => by split; exacts [le_rfl,pois_nonneg hx k])
        fun k => by split; exacts [pois_nonneg hx k,le_rfl]
    rw [e₁,← s₁.tsum_add s₂]
    exact tsum_congr fun k => by split <;> simp
  have h₂ : ∑' k : ℕ, (if k ∈ K then 0 else pois x k) = exp (-x)*beyond K x := by
    rw [beyond,← tsum_mul_left]
    exact tsum_congr fun k => by split <;> simp [pois]
  linarith

/-- Cauchy-Schwarz for the three masses. -/
theorem beyond_square (K : Finset ℕ) (hd : 0 < d) (hb : 0 < b) (hτ : 0 < τ) :
    beyond K (τ*b)^2 ≤ beyond K (τ*d)*beyond K (τ*(b^2/d)) := by
  have x₁ : 0 < τ*d := by positivity
  have x₂ : 0 < τ*b := by positivity
  have x₃ : 0 < τ*(b^2/d) := by positivity
  have p₁ := beyond_pos K x₁
  have p₂ := beyond_pos K x₂
  have h (t : ℝ) (ht : 0 < t) : 2*beyond K (τ*b) ≤
      t*beyond K (τ*d)+1/t*beyond K (τ*(b^2/d)) := by
    have s₁ := (beyond_summable K x₁.le).mul_left t
    have s₂ := (beyond_summable K x₂.le).mul_left 2
    have s₃ := (beyond_summable K x₃.le).mul_left (1/t)
    unfold beyond
    rw [← tsum_mul_left,← tsum_mul_left,← tsum_mul_left,← s₁.tsum_add s₃]
    refine s₂.tsum_le_tsum (fun k => ?_) (s₁.add s₃)
    split
    · simp
    let r := (b/d)^k
    have e₁ : (τ*b)^k = (τ*d)^k*r := by
      simp only [r]
      rw [← mul_pow]
      congr 1
      field_simp
    have e₂ : (τ*(b^2/d))^k = (τ*d)^k*r^2 := by
      simp only [r]
      rw [← pow_mul,mul_comm k 2,pow_mul,← mul_pow]
      congr 1
      field_simp
    rw [e₁,e₂]
    have e₃ : t*((τ*d)^k/(k.factorial:ℝ))+1/t*((τ*d)^k*r^2/k.factorial)-
        2*((τ*d)^k*r/k.factorial) = (τ*d)^k/k.factorial*((t-r)^2/t) := by
      field_simp
      ring
    have e₄ : 0 ≤ (τ*d)^k/(k.factorial:ℝ)*((t-r)^2/t) := by positivity
    linarith
  have h₁ := h (beyond K (τ*b)/beyond K (τ*d)) (div_pos p₂ p₁)
  rw [div_mul_cancel₀ _ p₁.ne',one_div_div,div_mul_eq_mul_div] at h₁
  have h₂ : beyond K (τ*b) ≤ beyond K (τ*d)*beyond K (τ*(b^2/d))/beyond K (τ*b) := by linarith
  rw [le_div_iff₀ p₂] at h₂
  rwa [pow_two]

/-- The factor by which a handful of marks may enlarge the distance. -/
def spreadCap (C : Type*) [Fintype C] (d b τ : ℝ) : ℝ :=
  2*(1+Fintype.card C)*(2*exp (τ*b+τ*(b^2/d)))

theorem spreadCap_pos : 0 < spreadCap C d b τ := by unfold spreadCap; positivity

variable {ν : FiniteLaw Z} {w : Z → Msg C}

theorem strength_mem (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (a : C) :
    strength N ν w a ∈ Set.Icc d b :=
  ⟨(ν.expect_const d).symm.le.trans (ν.expect_mono fun z => (field_mem hw a (w z)).1),
    (ν.expect_mono fun z => (field_mem hw a (w z)).2).trans_eq (ν.expect_const b)⟩

theorem spread (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (K : Finset ℕ)
    (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ) (u v : Msg C) :
    seen (handful N w K hν hτ) gapSq u v ≤ spreadCap C d b τ*gapSq u v := by
  have hb : 0 < b := by
    have := hw (Classical.arbitrary C) (Classical.arbitrary C)
    linarith [this.1,this.2]
  let H := handful N w K hν hτ
  let g := gapSq u v
  have hg : 0 ≤ g := gapSq_nonneg u v
  let E := exp (τ*b+τ*(b^2/d))
  have hx : 0 ≤ τ*(b^2/d) := by positivity
  have str (c : C) := strength_mem (ν := ν) (w := w) hw c
  -- nothing shown
  have h₁ : H.weight none u*gapSq (H.posterior none u) (H.posterior none v) ≤
      2*(1+Fintype.card C)*E*g := by
    have p := beyond_pos K (show 0 < τ*d by positivity)
    have kern (c : C) : (H.kernel c).weight none =
        exp (-(τ*strength N ν w c))*beyond K (τ*strength N ν w c) :=
      none_chance K (mul_nonneg hτ.le (hd.le.trans (str c).1))
    have lower (c : C) : exp (-(τ*b))*beyond K (τ*d) ≤ (H.kernel c).weight none := by
      rw [kern]
      exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (str c).2 hτ.le)))
        (beyond_mono K (by positivity) (mul_le_mul_of_nonneg_left (str c).1 hτ.le)) p.le
        (exp_pos _).le
    have upper (c : C) : (H.kernel c).weight none ≤ beyond K (τ*b) := by
      rw [kern]
      have h₂ := beyond_mono K (mul_nonneg hτ.le (hd.le.trans (str c).1))
        (mul_le_mul_of_nonneg_left (str c).2 hτ.le)
      have h₃ : exp (-(τ*strength N ν w c)) ≤ 1 := exp_le_one_iff.mpr (by
        have := mul_nonneg hτ.le (hd.le.trans (str c).1)
        linarith)
      exact (mul_le_of_le_one_left (beyond_pos K (mul_pos hτ (hd.trans_le (str c).1))).le h₃).trans h₂
    refine (gap_posterior H none u v (mul_pos (exp_pos _) p) lower upper).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hg
    rw [div_le_iff₀ (mul_pos (exp_pos _) p)]
    refine (beyond_square K hd hb hτ).trans ?_
    have h₄ := mul_le_mul_of_nonneg_left (beyond_le K hx) p.le
    refine h₄.trans_eq ?_
    simp only [E]
    rw [exp_add,exp_neg]
    have := (exp_pos (τ*b)).ne'
    field_simp
  -- some marks shown
  have h₂ (k : K) (z : Fin k → Z) : H.weight (some ⟨k,z⟩) u*
      gapSq (H.posterior (some ⟨k,z⟩) u) (H.posterior (some ⟨k,z⟩) v) ≤
      2*(1+Fintype.card C)*(exp (τ*b)*((τ*(b^2/d))^(k:ℕ)/(k:ℕ).factorial)*
        ∏ i, ν.weight (z i))*g := by
    have hp : 0 < ∏ i, ν.weight (z i) := Finset.prod_pos fun i _ => hν _
    have hf (c : C) : ∏ i, ν.weight (z i)*N.field c (w (z i)) =
        (∏ i, ν.weight (z i))*∏ i, N.field c (w (z i)) := Finset.prod_mul_distrib
    have hf₁ (c : C) : d^(k:ℕ) ≤ ∏ i, N.field c (w (z i)) := by
      have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k))) (fun _ _ => hd.le)
        fun i _ => (field_mem hw c (w (z i))).1
      simpa using this
    have hf₂ (c : C) : ∏ i, N.field c (w (z i)) ≤ b^(k:ℕ) := by
      have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k)))
        (fun i _ => hd.le.trans (field_mem hw c (w (z i))).1)
        fun i _ => (field_mem hw c (w (z i))).2
      simpa using this
    have hq : 0 < τ^(k:ℕ)/((k:ℕ).factorial:ℝ) := by positivity
    have kern (c : C) : (H.kernel c).weight (some ⟨k,z⟩) = exp (-(τ*strength N ν w c))*
        (τ^(k:ℕ)/((k:ℕ).factorial:ℝ))*∏ i, ν.weight (z i)*N.field c (w (z i)) := rfl
    have lower (c : C) : exp (-(τ*b))*(τ^(k:ℕ)/((k:ℕ).factorial:ℝ))*
        ((∏ i, ν.weight (z i))*d^(k:ℕ)) ≤ (H.kernel c).weight (some ⟨k,z⟩) := by
      rw [kern,hf]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (str c).2 hτ.le))) hq.le)
        (mul_le_mul_of_nonneg_left (hf₁ c) hp.le) (by positivity) (by positivity)
    have upper (c : C) : (H.kernel c).weight (some ⟨k,z⟩) ≤
        τ^(k:ℕ)/((k:ℕ).factorial:ℝ)*((∏ i, ν.weight (z i))*b^(k:ℕ)) := by
      rw [kern,hf]
      have h₃ : exp (-(τ*strength N ν w c)) ≤ 1 := exp_le_one_iff.mpr (by
        have := mul_nonneg hτ.le (hd.le.trans (str c).1)
        linarith)
      have h₄ : 0 ≤ ∏ i, N.field c (w (z i)) := (by positivity : 0 ≤ d^(k:ℕ)).trans (hf₁ c)
      exact mul_le_mul (mul_le_of_le_one_left hq.le h₃)
        (mul_le_mul_of_nonneg_left (hf₂ c) hp.le) (by positivity) hq.le
    refine (gap_posterior H (some ⟨k,z⟩) u v (by positivity) lower upper).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)) hg
    rw [exp_neg]
    have h₅ : (τ*(b^2/d))^(k:ℕ) = τ^(k:ℕ)*(b^(k:ℕ))^2/d^(k:ℕ) := by
      rw [mul_pow,div_pow,← pow_mul,← pow_mul,mul_comm 2]
      ring
    rw [h₅]
    have := (exp_pos (τ*b)).ne'
    field_simp
  have h₃ (k : K) : ∑ z : Fin k → Z, H.weight (some ⟨k,z⟩) u*
      gapSq (H.posterior (some ⟨k,z⟩) u) (H.posterior (some ⟨k,z⟩) v) ≤
      2*(1+Fintype.card C)*(exp (τ*b)*((τ*(b^2/d))^(k:ℕ)/(k:ℕ).factorial))*g := by
    refine (Finset.sum_le_sum fun z _ => h₂ k z).trans_eq ?_
    rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum]
    have h₄ : ∑ z : Fin k → Z, ∏ i, ν.weight (z i) = 1 :=
      (FiniteLaw.pi fun _ : Fin k => ν).total
    rw [h₄,mul_one]
  have h₄ : ∑ k : K, ∑ z : Fin k → Z, H.weight (some ⟨k,z⟩) u*
      gapSq (H.posterior (some ⟨k,z⟩) u) (H.posterior (some ⟨k,z⟩) v) ≤
      2*(1+Fintype.card C)*E*g := by
    refine (Finset.sum_le_sum fun k _ => h₃ k).trans ?_
    rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_coe_sort K fun k => (τ*(b^2/d))^k/(k.factorial:ℝ)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hg
    simp only [E]
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (exp_partial hx K) (exp_pos _).le
  unfold seen
  rw [Fintype.sum_option,Fintype.sum_sigma]
  refine (add_le_add h₁ h₄).trans_eq ?_
  unfold spreadCap
  ring

end Marks
end Visibility
