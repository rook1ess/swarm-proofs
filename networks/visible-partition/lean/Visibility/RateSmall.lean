module
public import Visibility.RatePotential

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! At small density the message operator is a contraction in the norm. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Visibility.Star
universe u
variable {L : Type u} [Fintype L] {M : SBM L} {d b r t : ℝ}

/-- The transfer bound without the term that has no child. -/
theorem transfer_small {g : ℕ → ℝ} {x s E : ℝ} (ht : 0 ≤ t)
    (hs : HasSum (fun j => pois t j*g j) x) (h₀ : g 0 = 0)
    (hle : ∀ j, |g j| ≤ s^j*(exp t*b^j*E)) : |x| ≤ (exp (t*s*b)-1)*E := by
  have hm := majorant_sum t b s E
  have hp : pois t 0*s^0*(exp t*b^0*E) = E := by
    have : pois t 0 = exp (-t) := by simp [pois]
    rw [this,pow_zero,pow_zero,mul_one,mul_one,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,
      one_mul]
  have he : HasSum (fun j : ℕ => if j = 0 then E else 0) E := by
    simpa using hasSum_ite_eq (0:ℕ) E
  have hd := hm.sub he
  have hb : |x| ≤ exp (t*s*b)*E-E := by
    apply le_of_tendsto_of_tendsto hs.abs hd
    apply Eventually.of_forall
    intro S
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (pois_nonneg ht _)]
    by_cases hj : j = 0
    · subst hj
      rw [h₀,abs_zero,mul_zero,hp]
      simp
    · simp only [hj,↓reduceIte,sub_zero]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hle j) (pois_nonneg ht _)
  linarith

variable {Y : Type*} [Fintype Y] (W : Side L Y)

theorem response_small (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (ht : 0 ≤ t) (μ ν : Law L) :
    radius (response M W ht μ ν) hd b r ≤ (exp (t*2*b)-1)*radius (gap μ ν) hd b r := by
  have hp := radius_nonneg (gap μ ν) hd hb hr
  have hb₀ := hd.trans_le hb
  have hz := div_nonneg hd.le hb₀.le
  have hl : pushRate d b r ≤ r := by
    unfold pushRate Mixer.contraction
    nlinarith
  have he : 0 ≤ exp (t*2*b)-1 := by
    have := Real.one_le_exp (show 0 ≤ t*2*b by positivity)
    linarith
  apply radius_le _ hd hb hr
  intro k g hg
  obtain ⟨F,hf,hs⟩ := sheet_eq (response M W ht μ ν) hd g k
  rw [hs]
  have hpush : |response M W ht μ ν (listTest hd g F)| ≤
      (exp (t*2*b)-1)*(radius (gap μ ν) hd b r*pushRate d b r^k) := by
    rw [response_eval]
    have h := (M.bpValue_sum ht μ (W.kernelTest (listTest hd g F))).sub
      (M.bpValue_sum ht ν (W.kernelTest (listTest hd g F)))
    simp only [← mul_sub] at h
    apply transfer_small ht h _ (star_compress M W hd hb hr hw hg hf ht μ ν)
    have h₁ (ρ : Law L) : ∫ v, M.test t (W.kernelTest (listTest hd g F)) v ∂draws ρ 0 =
        M.test t (W.kernelTest (listTest hd g F)) (Fin.elim0 : Children L 0) := by
      have hh (v : Children L 0) : M.test t (W.kernelTest (listTest hd g F)) v =
          M.test t (W.kernelTest (listTest hd g F)) Fin.elim0 :=
        congrArg _ (Subsingleton.elim _ _)
      rw [funext hh,integral_const,probReal_univ,one_smul]
    rw [h₁,h₁,sub_self]
  apply ((le_abs_self _).trans hpush).trans
  rw [mul_assoc (exp (t*2*b)-1)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (push_pos hd hb hr).le hl k) hp) he

/-- Two approximate fixed points at small density differ by at most their residuals. -/
theorem small_gap (hd : 0 < d) (hb : d < b) (hr : 1 < r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (ht : 0 ≤ t) (hs : exp (t*2*b) ≤ 3/2)
    (μ ν : Law L) :
    radius (gap ν μ) hd b r ≤ 2*(radius (errorMap M W ht μ) hd b r+
      radius (errorMap M W ht ν) hd b r) := by
  have h₁ := error_difference M W ht ν μ
  have h₂ := response_small W hd hb.le hr.le hw ht ν μ
  have h₃ : gap ν μ = (errorMap M W ht ν-errorMap M W ht μ)+response M W ht ν μ := by
    rw [h₁]
    abel
  have h₄ := radius_add hd hb.le hr.le (errorMap M W ht ν-errorMap M W ht μ)
    (response M W ht ν μ)
  rw [← h₃] at h₄
  have h₅ := radius_sub hd hb.le hr.le (errorMap M W ht ν) (errorMap M W ht μ)
  have h₆ := radius_nonneg (gap ν μ) hd hb.le hr.le
  have h₇ : (exp (t*2*b)-1)*radius (gap ν μ) hd b r ≤ 1/2*radius (gap ν μ) hd b r :=
    mul_le_mul_of_nonneg_right (by linarith) h₆
  linarith

end Rate
end Visibility
