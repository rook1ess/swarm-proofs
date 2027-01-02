module

public import Astra.LayerSigns

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology
variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)

theorem finite_layers (k : ℕ) :
    ∃ J : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ D : Evaluator L, Limited D →
      SampleBound D 1 S.testBase → (∀ j ≤ J, |S.layerRead j D| ≤ ε) →
      ∀ f, SampleTest k f → |D f| ≤ 1/2 := by
  by_contra! h
  let a (i : ℕ) := 1/((i+1:ℕ):ℝ)
  have hh i := h i (a i) (by unfold a; positivity)
  choose D hd hb hv f hf he using hh
  have hs : Tendsto a atTop (𝓝 0) := tendsto_size.const_div_atTop _
  have hl (j : ℕ) : Dies atTop (fun i => S.layerRead j (D i)) :=
    dies_of_bound hs ((eventually_ge_atTop j).mono fun i hi => hv i j hi)
  have hr := (S.signed_moments D hd hb hl k).mul (Fintype.card (Labels (k+2) L))
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hr (1/4) (by norm_num)).exists
  rw [Real.dist_eq,sub_zero] at hi
  have hw := (word_square (hd i).1 ((hf i).pad (show k ≤ k+2 by omega))).trans_lt
    ((le_abs_self _).trans_lt hi)
  nlinarith [he i,sq_abs (D i (f i))]

theorem layer_witness (k : ℕ) :
    ∃ J : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ μ ν : Law L, Centered μ → Centered ν →
    ∀ a : ℝ, 0 < a → SampleBound (gapEval μ ν) a S.testBase →
      (∃ f, SampleTest k f ∧ a/2 < |gapEval μ ν f|) →
      ∃ j ≤ J, ε*a^2 < |S.fadedPair j (gapEval μ ν)| := by
  obtain ⟨J,ε,hε,h⟩ := S.finite_layers k
  have hp := S.lower_pos
  refine ⟨J,S.lower*ε,by positivity,?_⟩
  intro μ ν hμ hν a ha hb hf
  obtain ⟨f,hf,hz⟩ := hf
  let E := gapEval μ ν
  have he j : S.layerRead j (normalizeEval E a) = S.layerRead j E / a^2 := by
    have hc : Continuous (Function.uncurry (fun u v : Msg L => 1-(-S.fadedTime j)*tensor coord u v)) :=
      continuous_const.sub (continuous_const.mul (tensor_cont coord_sample))
    have ht (u v : Msg L) : 0 < 1-(-S.fadedTime j)*tensor coord u v :=
      pos_of_mul_pos_right ((S.link_pos _ _).trans_eq (S.link_layers u v j)) (S.fadedScale_pos j).le
    let H u v := Λ (1-(-S.fadedTime j)*tensor coord (u : Msg L) v)
    have hg : Continuous (Function.uncurry H) :=
      ((hc.mul (hc.log fun z => (ht z.1 z.2).ne')).sub hc).add continuous_const
    change E (fun u => E (H u)/a)/a = E (fun u => E (H u))/a^2
    have hx : Continuous (fun u => E (H u)) := gap_cont μ ν hg
    have hy : E (fun u => a⁻¹*E (H u)) = a⁻¹*E (fun u => E (H u)) :=
      (linear_gap μ ν).scale hx _
    simp_rw [div_eq_inv_mul,hy]
    ring
  by_contra! hn
  have ht j (hj : j ≤ J) : |S.layerRead j (normalizeEval E a)| ≤ ε := by
    rw [he,abs_div,abs_of_pos (sq_pos_of_pos ha),div_le_iff₀ (sq_pos_of_pos ha)]
    have hi := hn j hj
    rw [S.layerRead_eq j hμ hν,abs_mul,abs_of_pos (S.fadedScale_pos j)] at hi
    have hl : S.lower ≤ S.fadedScale j := by
      unfold lower fadedScale fadedRate
      rw [pow_succ]
      exact sub_le_sub_left (mul_le_of_le_one_left S.hr.1.le
        (pow_le_one₀ S.hr.1.le S.hr.2.le)) _
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hi
  have hh := h _ ((limited_gap μ ν).normalize a) (hb.normalize ha) ht f hf
  rw [normalizeEval,abs_div,abs_of_pos ha,div_le_iff₀ ha] at hh
  linarith

end Astra.Sym
