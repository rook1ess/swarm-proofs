module

public import Astra.Enriched

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology FiniteLaw

namespace Binary
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (p : FiniteLaw X) (w : X → I → ℝ)

theorem divergence_zero : divergence p w 0 = 0 := by
  have ht (x) : kernel w 0 x = trial (fun _ => 1) 0 := by simp [kernel,trial]
  have hm (g) : mass p w 0 g = nullMass I 0 g := by
    change p.expect (fun x => (kernel w 0 x).weight g) = _
    simp only [ht,expect_const]; rfl
  unfold divergence kl perspective
  apply Finset.sum_eq_zero
  intro g _
  rw [hm]
  by_cases h : nullMass I 0 g = 0
  · rw [h,zero_mul]
  · rw [div_self h,Λ_one,mul_zero]

def likelihoodAt (t : ℝ) (g : Obs I) (x : X) :=
  ∏ i, if g i then w x i else (1-t*w x i)/(1-t)

theorem likelihood_eq {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ x, Valid (w x) t)
    (g : Obs I) : mass p w t g / nullMass I t g = p.expect (likelihoodAt w t g) := by
  change p.expect (fun x => (trial (w x) t).weight g) / _ = _
  rw [← expect_div]
  apply expect_congr
  intro x
  unfold trial nullMass likelihoodAt
  simp only [trial,FiniteLaw.pi,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [coin,clip_eq (hw x i).1.le (hw x i).2.le,mul_one,clip_eq ht.1.le ht.2.le]
  split
  · exact mul_div_cancel_left₀ _ ht.1.ne'
  · rfl

theorem null_cont (I : Type*) [Fintype I] [DecidableEq I] (g : Obs I) :
    Continuous (fun t => nullMass I t g) := by
  simp only [nullMass,trial,FiniteLaw.pi,coin,clip,mul_one]
  apply continuous_finsetProd
  intro i _
  by_cases h : g i = true <;> simp [h] <;> fun_prop

omit [DecidableEq I] in
theorem likelihood_cont (g : Obs I) :
    ContinuousAt (fun t => p.expect (likelihoodAt w t g)) 0 := by
  unfold expect likelihoodAt
  apply tendsto_finsetSum
  intro x _
  apply continuousAt_const.mul
  apply tendsto_finsetProd
  intro i _
  by_cases hb : g i = true <;> simp only [hb,↓reduceIte]
  · exact continuousAt_const
  · exact (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
      (continuousAt_const.sub continuousAt_id) (by norm_num)

theorem divergence_cont {h : ℝ} (hh : 1 ≤ h) (hw : Bounded w h) :
    ContinuousWithinAt (divergence p w) (Set.Ici 0) 0 := by
  let z := fun t g => p.expect (likelihoodAt w t g)
  let f := fun t => ∑ g, nullMass I t g * Λ (z t g)
  have hpos (g) : 0 < z 0 g := by
    apply expect_pos
    intro x
    apply Finset.prod_pos; intro i _
    split; exact (hw x i).1; norm_num
  have hc : ContinuousAt f 0 := by
    apply tendsto_finsetSum
    intro g _
    have hu : ContinuousAt (fun t => z t g) 0 := likelihood_cont p w _
    exact (null_cont I g).continuousAt.mul
      (((hu.mul (hu.log (hpos g).ne')).sub hu).add continuousAt_const)
  have he (t : ℝ) (ht : 0 ≤ t) (hs : t*h < 1/2) : divergence p w t = f t := by
    rcases ht.eq_or_lt with h₀|h₀
    · subst t
      rw [divergence_zero]
      symm; apply Finset.sum_eq_zero
      intro g _
      by_cases hg : ∃ i, g i = true
      · obtain ⟨i,hi⟩ := hg
        have hz : nullMass I 0 g = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [coin,hi,clip]
        rw [hz,zero_mul]
      push Not at hg
      have hh : z 0 g = 1 := by
        unfold z likelihoodAt; simp [hg]
      rw [hh,Λ_one,mul_zero]
    have sm : Small t h := ⟨h₀,hh,hs.le⟩
    unfold divergence kl perspective f z
    simp only [likelihood_eq p w sm.domain (valid sm hw)]
  have hd : ∀ᶠ t in 𝓝[Set.Ici (0:ℝ)] 0, t*h < 1/2 :=
    ((continuousAt_id.mul continuousAt_const).continuousWithinAt
      (s := Set.Ici (0:ℝ))).eventually (gt_mem_nhds (by norm_num))
  unfold ContinuousWithinAt
  rw [he 0 le_rfl (by norm_num)]
  exact hc.continuousWithinAt.tendsto.congr'
    ((eventually_mem_nhdsWithin.and hd).mono fun t ht => (he _ ht.1 ht.2).symm)

end Binary
end Astra
