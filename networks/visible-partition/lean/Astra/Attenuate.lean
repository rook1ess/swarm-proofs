module

public import Astra.ChainAverage

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory
variable {L : Type} [Fintype L] [Nontrivial L] {μ ν : Law L}
    {f : Msg L → ℝ}

def NonnegTest (f : Msg L → ℝ) :=
  Continuous f ∧ ∀ μ : Law L, Centered μ → 0 ≤ evalLaw μ f

namespace Sym
variable (S : Sym L)
def fade (x : Msg L) := S.revise (origin L) x

theorem fade_cont : Continuous S.fade := S.revise_cont.comp (continuous_const.prodMk continuous_id)

theorem fade_val (x : Msg L) (i : L) :
    (S.fade x).val i = (1-S.r)*(qreal L)⁻¹+S.r*x.val i := by
  change (qreal L)⁻¹*S.row i x/S.link (origin L) x = _
  rw [S.link_comm,link_origin]
  unfold row
  have := qpos L
  field_simp
  ring

def fadeLaw (μ : Law L) : Law L :=
  ⟨μ.toMeasure.map S.fade,by
    constructor
    rw [Measure.map_apply S.fade_cont.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem fade_int (μ : Law L) (hf : Continuous f) :
    evalLaw (S.fadeLaw μ) f = evalLaw μ (fun u => f (S.fade u)) :=
  integral_map S.fade_cont.measurable.aemeasurable hf.aestronglyMeasurable

theorem fade_center (hm : Centered μ) : Centered (S.fadeLaw μ) := by
  intro i
  have he := S.fade_int μ (coord_cont i)
  rw [evalLaw,evalLaw] at he
  rw [he]
  simp only [fade_val]
  rw [integral_add (integrable_const _) ((compact_int (coord_cont i)).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,hm]
  ring

theorem fade_positive (hf : NonnegTest f) : NonnegTest (fun u => f (S.fade u)) :=
  ⟨hf.1.comp S.fade_cont,fun μ hm => (S.fade_int μ hf.1) ▸ hf.2 _ (S.fade_center hm)⟩

theorem fade_contraction [DecidableEq L] :
    sizeAt S.testBase (gapEval (S.fadeLaw μ) (S.fadeLaw ν)) ≤
      sizeAt S.testBase (gapEval μ ν) := by
  apply SampleBound.size_le
  intro k f hf
  have hv : gapEval (S.fadeLaw μ) (S.fadeLaw ν) f =
      gapEval μ ν (fun u => f (S.fade u)) :=
    congrArg₂ (· - ·) (S.fade_int μ hf.cont) (S.fade_int ν hf.cont)
  rw [hv]
  obtain ⟨T,Q,hT,he⟩ := S.child_channel (origin L)
  have hh := hT.contract (linear_gap μ ν) ((limited_gap μ ν).attain S.base_gt.le) hf
  have hg u : S.fade u = T u := by rw [fade,he,S.revise_trivial]
  simp_rw [hg]
  refine hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ k)
    ((limited_gap μ ν).size_nonneg S.base_gt.le))
  · exact add_nonneg S.share_range.1.le (mul_nonneg (sub_nonneg.mpr S.share_range.2.le)
      (one_pos.trans S.base_gt).le)
  nlinarith [S.base_gt,S.share_range.1]

theorem fade_response (μ : Law L) (f : C(Msg L,ℝ)) :
    S.response μ f 1 = evalLaw μ (fun u => f (S.fade u)) := by
  rw [response_succ,response_zero]
  simp only [transfer,ContinuousMap.coe_mk,advanceTest,S.link_comm (origin L),
    link_origin,one_mul]
  rfl

end Sym
end Astra
