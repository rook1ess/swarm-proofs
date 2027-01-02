module

public import Astra.ReadWitness

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {M : ℝ}

theorem raw_witness (hM : 0 < M) :
    ∃ (k : ℕ) (c : ℝ), 0 < c ∧
    ∀ {t : ℝ} {A : Supply L} (h : Fits M t A) {μ ν : Law L} {e : ℝ},
      S.GapError M (raw h) μ ν e →
      let a := sizeAt S.testBase (gapEval μ ν)
      0 < a → e ≤ a/4 → c ≤ t ∧ ∃ f, SampleTest k f ∧ a/2 < |gapEval μ ν f| := by
  obtain ⟨B,r,hB,hr,hb,hh⟩ := S.read_tail hM
  have hp := one_pos.trans S.base_gt
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hr hp).le
    ((div_lt_one hp).mpr hb)).const_mul (B*M)
  rw [mul_zero] at hl
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hl.eventually_le_const (show (0:ℝ) < 1/4 by norm_num))
  refine ⟨K,1/(2*B),by positivity,?_⟩
  intro t A h μ ν e he a ha hs
  have hv := hh h he (show e ≤ a by linarith) ((limited_gap μ ν).attain S.base_gt.le)
  have ht := h.time
  have hj : t ≤ M := by linarith [A.nonneg,h.cap]
  constructor
  · have hx : SampleBound (gapEval μ ν) (e+B*t*a) S.testBase := by
      intro k f hf
      rw [add_mul]
      exact (S.raw_sum_bound he hv k hf).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hb.le k) (by positivity)))
    have hz : a ≤ e+B*t*a := hx.size_le
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*B)]
    apply le_of_mul_le_mul_right _ ha
    linarith only [hz,hs,ha]
  by_contra! ho
  have hx : SampleBound (gapEval μ ν) (a/2) S.testBase := by
    intro k f hf
    rcases le_total k K with hq|hq
    · exact (ho f (hf.pad hq)).trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ S.base_gt.le))
    have hn := hK k hq
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hp k)] at hn
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hB.le)
      (pow_nonneg hr.le k)
    apply (S.raw_sum_bound he hv k hf).trans
    linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le k),
      mul_le_mul_of_nonneg_right (hl.trans hn) ha.le]
  have : a ≤ a/2 := hx.size_le
  linarith only [this,ha]

theorem read_detection (hM : 0 < M) :
    ∃ (J : ℕ) (ε c : ℝ), 0 < ε ∧ 0 < c ∧
    ∀ {t : ℝ} {A : Supply L} (h : Fits M t A) {μ ν : Law L} {e : ℝ},
      Centered μ → Centered ν → S.GapError M (raw h) μ ν e →
      let a := sizeAt S.testBase (gapEval μ ν)
      0 < a → e ≤ a/4 → c ≤ t ∧ ∃ j ≤ J, ε*a^2 < |S.fadedPair j (gapEval μ ν)| := by
  obtain ⟨k,c,hc,hk⟩ := S.raw_witness hM
  obtain ⟨J,ε,hε,hj⟩ := S.layer_witness k
  refine ⟨J,ε,c,hε,hc,?_⟩
  intro t A h μ ν e hm hn he a ha hs
  obtain ⟨ht,hf⟩ := hk h he ha hs
  exact ⟨ht,hj μ ν hm hn a ha ((limited_gap _ _).attain S.base_gt.le) hf⟩

end Astra.Sym
