module
public import Visibility.UpdateEquality

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
variable {L I : Type*} [Fintype L] [Fintype I]

def pooled (p : FiniteLaw I) (x : I → Law L) : Law L :=
  ⟨Measure.sum (fun i => ENNReal.ofReal (p.weight i) • (x i).toMeasure),by
    rw [isProbabilityMeasure_iff,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i),p.total,ENNReal.ofReal_one]⟩

theorem pooled_eval (p : FiniteLaw I) (x : I → Law L) {g : Msg L → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂(pooled p x).toMeasure = p.expect (fun i => ∫ u, g u ∂(x i).toMeasure) := by
  have hi : Integrable g (pooled p x).toMeasure := compact_int hg
  change ∫ u, g u ∂Measure.sum (fun i => ENNReal.ofReal (p.weight i) • (x i).toMeasure) = _
  change Integrable g (Measure.sum (fun i => ENNReal.ofReal (p.weight i) • (x i).toMeasure)) at hi
  rw [integral_sum_measure hi,tsum_fintype]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (p.nonneg _),smul_eq_mul,expect]

open scoped Classical in
def vertex (a : L) : Msg L := ⟨fun b => if b = a then 1 else 0,
  fun b => by by_cases h : b = a <;> simp [h],by simp⟩

theorem linear_vertex (c : L → ℝ) (a) : linearTest c (vertex a) = c a := by
  classical
  simp [linearTest,vertex]

namespace SBM
variable (M : SBM L)

scoped instance domainOrder : PartialOrder M.Domain where
  le x y := Astra.Refines x.val y.val
  le_refl x := Astra.Refines.refl _
  le_trans _ _ _ := Astra.Refines.trans
  le_antisymm _ _ h h' := Subtype.ext (Astra.Refines.antisymm h h')

theorem domain_le {x y : M.Domain} : x ≤ y ↔ Astra.Refines x.val y.val := Iff.rfl

scoped instance domainClosed : OrderClosedTopology M.Domain := by
  constructor
  let E (f : Msg L → ℝ) (x : M.Domain) := ∫ u, f u ∂x.val.toMeasure
  have H : {p : M.Domain × M.Domain | p.1 ≤ p.2} =
      ⋂ f, ⋂ _ : Supported f, {p | E f p.1 ≤ E f p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,domain_le,Astra.Refines,E]
  rw [H]
  refine isClosed_iInter fun f => isClosed_iInter fun hf => ?_
  have hc : Continuous (E f) := (law_cont hf.1).comp continuous_subtype_val
  exact isClosed_le (hc.comp continuous_fst) (hc.comp continuous_snd)

def bottom : M.Domain := ⟨M.blind,M.blind_prior⟩

def fullLaw : Law L := pooled M.prior (fun a => ⟨Measure.dirac (vertex a),inferInstance⟩)

theorem full_eval {g : Msg L → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂M.fullLaw.toMeasure = M.prior.expect (fun a => g (vertex a)) := by
  apply Eq.trans (pooled_eval M.prior (fun a => ⟨Measure.dirac (vertex a),inferInstance⟩) hg)
  exact expect_congr _ fun a => integral_dirac _ _

def top : M.Domain := ⟨M.fullLaw,by
  classical
  intro i
  rw [M.full_eval (coord_cont i)]
  simp [expect,vertex]⟩

theorem bot_le (a : M.Domain) : M.bottom ≤ a := M.blind_le a.property

theorem le_full (a : M.Domain) : a ≤ M.top := by
  intro g hg
  change _ ≤ ∫ u, g u ∂M.fullLaw.toMeasure
  rw [M.full_eval hg.1]
  let c := fun i => g (vertex i)
  have he : M.prior.expect c = linearTest c M.centre :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [show (fun i => g (vertex i)) = c from rfl,he,← M.linear_mean a.property]
  apply integral_mono (compact_int hg.1) (compact_int (linear_cont c))
  intro u
  obtain ⟨d,hd,hle⟩ := hg.2 u
  rw [← hd]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (u.property.1 i)
  exact (linear_vertex d i).symm.le.trans (hle _)

def pool (p : FiniteLaw I) (x : I → M.Domain) : M.Domain :=
  ⟨pooled p (fun i => (x i).val),by
    intro a
    rw [pooled_eval _ _ (coord_cont a)]
    exact (p.expect_congr (fun i => (x i).property a)).trans (p.expect_const _)⟩

theorem pool_eval (p : FiniteLaw I) (x : I → M.Domain) {g : Msg L → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂(M.pool p x).val.toMeasure = p.expect (fun i => ∫ u, g u ∂(x i).val.toMeasure) :=
  pooled_eval p _ hg

theorem pool_const (p : FiniteLaw I) (a : M.Domain) : M.pool p (fun _ => a) = a := by
  apply le_antisymm
  · intro g hg
    rw [M.pool_eval _ _ hg.1,expect_const]
  · intro g hg
    rw [M.pool_eval _ _ hg.1,expect_const]

theorem pool_mono (p : FiniteLaw I) {x y : I → M.Domain} (h : ∀ i, x i ≤ y i) :
    M.pool p x ≤ M.pool p y := by
  intro g hg
  rw [M.pool_eval _ _ hg.1,M.pool_eval _ _ hg.1]
  exact expect_mono _ fun i => h i _ hg

theorem pool_cont (p : FiniteLaw I) : Continuous (M.pool p) := by
  unfold pool
  apply Continuous.subtype_mk
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  simp only [pooled_eval _ _ f.continuous,expect]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    ((law_cont f.continuous).comp (continuous_subtype_val.comp (continuous_apply i)))

end SBM
end Visibility
