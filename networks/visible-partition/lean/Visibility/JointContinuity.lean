module
public import Visibility.SupportLine

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

/-- Continuity with both the mark law and the integrated test varying. -/
theorem joint_draws {L : Type*} [Fintype L] {X : Type*} [TopologicalSpace X] {k : ℕ}
    {μ : X → Law L} (hm : Continuous μ) {f : X → Children L k → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ v, f x v ∂draws (μ x) k) := by
  let F : C(X,C(Children L k,ℝ)) := (⟨Function.uncurry f,hf⟩ : C(X × Children L k,ℝ)).curry
  apply continuous_iff_continuousAt.mpr
  intro x
  have hbase : Tendsto (fun y => ∫ v, f x v ∂draws (μ y) k) (𝓝 x)
      (𝓝 (∫ v, f x v ∂draws (μ x) k)) :=
    ((draws_cont (F x).continuous).comp hm).continuousAt
  have hn : Tendsto (fun y => ‖F y - F x‖) (𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp F.continuous.continuousAt
  have hz : Tendsto (fun y => (∫ v, f y v ∂draws (μ y) k) - ∫ v, f x v ∂draws (μ y) k)
      (𝓝 x) (𝓝 0) := by
    apply squeeze_zero_norm' _ hn
    exact Eventually.of_forall fun y => by
      have hc (u) : Continuous (f u) := (F u).continuous
      rw [← integral_sub (compact_int (hc y)) (compact_int (hc x))]
      simpa only [probReal_univ,mul_one] using
        norm_integral_le_of_norm_le_const (f := fun v => f y v - f x v) (μ := draws (μ y) k)
          (Eventually.of_forall fun v => (F y - F x).norm_coe_le_norm v)
  unfold ContinuousAt
  simpa only [sub_add_cancel,zero_add] using hz.add hbase

theorem pois_cont (k : ℕ) : Continuous (fun t => pois t k) := by unfold pois; fun_prop

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L)

abbrev Band (R : ℝ) := Set.Icc (0 : ℝ) R × M.Domain

def jointUpdate (R : ℝ) (z : M.Band R) := M.iterateBP z.1.property.1 z.2
def jointValue (R : ℝ) (z : M.Band R) := M.potential z.1.val z.2.val

theorem joint_update_cont (R : ℝ) : Continuous (M.jointUpdate R) := by
  unfold jointUpdate iterateBP
  apply Continuous.subtype_mk
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  let g := fun k (z : M.Band R) => pois z.1.val k *
    ∫ v, M.test z.1.val f v ∂draws z.2.val k
  have he (z : M.Band R) : (∫ u, f u ∂(M.updateLaw z.1.property.1 z.2.property).toMeasure) =
      ∑' k, g k z := (M.series z.1.property.1 z.2.property f.continuous).sum.tsum_eq.symm
  simp only [he]
  obtain ⟨u,hu,hb⟩ := M.uniform_test R f
  apply continuous_tsum (f := g) _ hu (fun i z => hb i _ z.1.property z.2.val)
  intro k
  apply ((pois_cont k).comp (continuous_subtype_val.comp continuous_fst)).mul
  apply joint_draws (continuous_subtype_val.comp continuous_snd)
  have h : Continuous (fun z : M.Band R × Children L k => (z.1.1.val,z.2)) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd
  exact (M.mass_joint.mul (f.continuous.comp M.root_joint)).comp h

set_option maxHeartbeats 600000 in
theorem joint_value_cont (R : ℝ) : Continuous (M.jointValue R) := by
  let g := fun k (z : M.Band R) => pois z.1.val k * M.site z.1.val z.2.val k
  have he (z : M.Band R) : M.psi z.1.val z.2.val = ∑' k, g k z :=
    (M.site_sum z.1.property.1 z.2.val).tsum_eq.symm
  unfold jointValue potential
  simp only [he]
  apply Continuous.sub _ ((continuous_subtype_val.comp continuous_fst).mul
    (M.H_cont.comp (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨u,hu,hb⟩ := M.uniform_site R 0
  apply continuous_tsum (f := g) _ hu (fun i z => hb i _ z.1.property z.2.val)
  intro k
  apply ((pois_cont k).comp (continuous_subtype_val.comp continuous_fst)).mul
  apply joint_draws (k := k) (μ := fun z : M.Band R => z.2.val)
    (f := fun z v => Λ (M.mass z.1.val v)) (continuous_subtype_val.comp continuous_snd)
  have h : Continuous (fun z : M.Band R × Children L k => (z.1.1.val,z.2)) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd
  have hΛ : Continuous (fun z : ℝ × Children L k => Λ (M.mass z.1 z.2)) :=
    ((M.mass_joint.mul (M.mass_joint.log fun z => (M.mass_pos z.1 z.2).ne')).sub
      M.mass_joint).add continuous_const
  exact hΛ.comp h

end SBM
end Visibility
