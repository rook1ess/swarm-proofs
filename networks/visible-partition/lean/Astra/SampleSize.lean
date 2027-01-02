module

public import Astra.TestRates

@[expose] public section
noncomputable section
namespace Astra

variable {L : Type} [Fintype L]
    {D E : Evaluator L} {r M A : ℝ}

def Limited (D : Evaluator L) := LinearEval D ∧ ∃ M : ℝ, BoundedEval D M

def sizeAt (r : ℝ) (D : Evaluator L) := sInf {a : ℝ | SampleBound D a r}

theorem BoundedEval.raw (h : BoundedEval D M) (hr : 1 ≤ r) : SampleBound D M r := by
  intro k f hf
  have he := h f hf.cont hf.bound
  exact he.trans (le_mul_of_one_le_right ((abs_nonneg _).trans he) (one_le_pow₀ hr))

theorem sample_lower : BddBelow {a : ℝ | SampleBound D a r} :=
  ⟨0,fun _ ha => SampleBound.nonneg ha⟩

theorem SampleBound.size_le (h : SampleBound D A r) : sizeAt r D ≤ A :=
  csInf_le sample_lower h

theorem Limited.attain (h : Limited D) (hr : 1 ≤ r) : SampleBound D (sizeAt r D) r := by
  obtain ⟨M,hM⟩ := h.2
  intro k f hf
  have hp := pow_pos (one_pos.trans_le hr) k
  rw [← div_le_iff₀ hp]
  exact le_csInf ⟨M,hM.raw hr⟩ fun a ha =>
    (div_le_iff₀ hp).mpr ((show SampleBound D a r from ha) k f hf)

theorem Limited.size_nonneg (h : Limited D) (hr : 1 ≤ r) : 0 ≤ sizeAt r D :=
  (h.attain hr).nonneg

theorem Limited.diff (h : Limited D) (h' : Limited E) : Limited (fun f => D f-E f) := by
  constructor
  · intro f g hf hg a b
    simp only [h.1 f g hf hg,h'.1 f g hf hg]
    ring
  obtain ⟨M,hm⟩ := h.2
  obtain ⟨N,hn⟩ := h'.2
  refine ⟨M+N,fun f hf hv => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (hm _ hf hv) (hn _ hf hv))

theorem size_sub (h : Limited D) (h' : Limited E) (hr : 1 ≤ r) :
    sizeAt r (fun f => D f-E f) ≤ sizeAt r D+sizeAt r E := by
  apply SampleBound.size_le
  intro k f hf
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h.attain hr k f hf) (h'.attain hr k f hf))

open MeasureTheory Filter

def evalLaw (μ : Law L) : Evaluator L := fun f => ∫ u, f u ∂μ.toMeasure

theorem limited_law (μ : Law L) : Limited (evalLaw μ) := by
  constructor
  · intro f g hf hg a b
    simp only [evalLaw,integral_add ((compact_int hf).const_mul _) ((compact_int hg).const_mul _),
      integral_const_mul]
  refine ⟨1,fun f _ hv => ?_⟩
  rw [evalLaw,← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using!
    norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (f := f) (C := 1)
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hv _)

theorem limited_gap (μ ν : Law L) : Limited (gapEval μ ν) := (limited_law μ).diff (limited_law ν)

end Astra
