module

public import Astra.PowerProbe

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology
variable {ι : Type*} {l : Filter ι} {b C : ℝ}

def Dies (l : Filter ι) (f : ι → ℝ) := Tendsto f l (𝓝 0)

theorem Dies.add {f g : ι → ℝ} (h : Dies l f) (h' : Dies l g) :
    Dies l (fun i => f i+g i) := by simpa only [zero_add] using! Tendsto.add h h'

theorem Dies.sub {f g : ι → ℝ} (h : Dies l f) (h' : Dies l g) :
    Dies l (fun i => f i-g i) := by simpa only [sub_zero] using! Tendsto.sub h h'

theorem Dies.mul {f : ι → ℝ} (h : Dies l f) (a : ℝ) :
    Dies l (fun i => a*f i) := by simpa only [mul_zero] using! Tendsto.const_mul a h

theorem Dies.strip {f : ι → ℝ} {a : ℝ} (ha : a ≠ 0) (h : Dies l (fun i => a*f i)) :
    Dies l f := by simpa only [inv_mul_cancel_left₀ ha] using! h.mul a⁻¹

theorem Dies.sum {I : Type*} (s : Finset I) {f : I → ι → ℝ}
    (h : ∀ j ∈ s, Dies l (f j)) : Dies l (fun i => ∑ j ∈ s, f j i) := by
  simpa only [Finset.sum_const_zero] using!
    (tendsto_finsetSum s (f := f) (fun j hj => show Tendsto (f j) l (𝓝 0) from h j hj))

theorem dies_of_near {f : ι → ℝ}
    (h : ∀ ε > 0, ∃ g, Dies l g ∧ ∀ i, |f i - g i| ≤ ε) : Dies l f := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hh⟩ := h (ε/2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp hg _ (half_pos hε)] with i hi
  rw [Real.dist_eq] at hi ⊢
  linarith only [hi,hh i,abs_sub_le (f i) (g i) 0]

theorem series_tail {a : ℕ → ℝ} (k : ℕ) (hb : 0 < b) (hc : 0 ≤ C)
    (ha : ∀ n, |a n| ≤ C*b^(n+2)) {t v : ℝ} (ht : 0 < t) (hs : b*t ≤ 1/2)
    (hv : HasSum (fun n => a n*t^(n+2)) v) :
    |a k - (v - ∑ n ∈ Finset.range k, a n*t^(n+2))/t^(k+2)| ≤
    2*C*b^(k+3)*t := by
  have h := (hasSum_nat_add_iff' (k+1)).mpr hv
  rw [Finset.sum_range_succ] at h
  have hg := (hasSum_geometric_of_lt_one (mul_pos hb ht).le (show b*t < 1 by linarith)).mul_left
    (C*(b*t)^(k+3))
  have hu (n : ℕ) : |a (n+(k+1))*t^(n+(k+1)+2)| ≤ C*(b*t)^(k+3)*(b*t)^n := by
    rw [abs_mul,abs_pow,abs_of_pos ht]
    apply (mul_le_mul_of_nonneg_right (ha _) (pow_nonneg ht.le _)).trans_eq
    rw [mul_assoc,← mul_pow, mul_assoc,← pow_add,show n+(k+1)+2=k+3+n by omega]
  have hr := abs_le.mpr (And.intro (hasSum_le (fun n => (abs_le.mp (hu n)).1) hg.neg h)
    (hasSum_le (fun n => (abs_le.mp (hu n)).2) h hg))
  rw [← mul_div_cancel_right₀ (a k) (pow_pos ht (k+2)).ne',← sub_div,abs_div,abs_of_pos (pow_pos ht _),
    div_le_iff₀ (pow_pos ht _),abs_sub_comm,sub_sub]
  apply hr.trans
  have hp : (1-b*t)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-b*t)]
    linarith
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C*(b*t)^(k+3))).trans_eq (by ring)

theorem series_detect (hb : 0 < b) (hc : 0 < C)
    (a : ℕ → ι → ℝ) (ha : ∀ n i, |a n i| ≤ C*b^(n+2))
    (hs : ∀ ε > 0, ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ v : ι → ℝ, Dies l v ∧
      ∀ i, HasSum (fun n => a n i*t^(n+2)) (v i)) (k : ℕ) : Dies l (a k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    apply dies_of_near
    intro ε hε
    obtain ⟨t,ht,hh,v,hv,h⟩ := hs (min (1/2/b) (ε/(2*C*b^(k+3)))) (by positivity)
    have h₁ := (lt_div_iff₀ hb).mp ((lt_min_iff.mp hh).1)
    have h₂ := (lt_div_iff₀ (by positivity : 0 < 2*C*b^(k+3))).mp ((lt_min_iff.mp hh).2)
    refine ⟨fun i => (v i-∑ n ∈ Finset.range k, a n i*t^(n+2))/t^(k+2),?_,?_⟩
    · have hl : Dies l (fun i => ∑ n ∈ Finset.range k, a n i*t^(n+2)) := by
        apply Dies.sum (f := fun n i => a n i*t^(n+2))
        intro n hn
        simpa only [mul_comm (t^_)] using! (ih n (Finset.mem_range.mp hn)).mul (t^(n+2))
      simpa only [div_eq_inv_mul] using! (hv.sub hl).mul (t^(k+2))⁻¹
    intro i
    exact (series_tail k hb hc.le (fun n => ha n i) ht (by linarith) (h i)).trans (by linarith)

end Astra
