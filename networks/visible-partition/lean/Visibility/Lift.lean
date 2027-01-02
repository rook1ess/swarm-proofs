module
public import Visibility.BPOperator

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

open MeasureTheory

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {k : ℕ}

def splitWeight (v : C → ℝ) (a : L) :=
  M.prior.weight a * (v (π.val a) / (M.coarsePrior π).weight (π.val a))

theorem split_sum (v : C → ℝ) (f : L → ℝ) :
    (∑ a, M.splitWeight π v a * f a) = ∑ c, v c * (M.within π c).expect f := by
  simp only [expect,within,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun c a => v c *
    (M.part π c a / (M.coarsePrior π).weight c * f a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (π.val a)]
  · simp only [part,↓reduceIte,splitWeight]
    ring
  · intro c _ hc
    simp [part,Ne.symm hc]
  · simp

theorem split_total (v : C → ℝ) : (∑ a, M.splitWeight π v a) = ∑ c, v c := by
  simpa using M.split_sum π v (fun _ => 1)

def liftMsg (v : Msg C) : Msg L :=
  ⟨M.splitWeight π v.val,fun a => mul_nonneg (M.full a).le
    (div_nonneg (v.property.1 _) (M.coarse_pos π _).le),
    (M.split_total π v.val).trans v.property.2⟩

theorem lift_cont : Continuous (M.liftMsg π) :=
  Continuous.subtype_mk (continuous_pi fun a =>
    continuous_const.mul ((coord_cont (π.val a)).div_const _)) _

theorem field_lift (he : M.Equitable π) (a : L) (v : Msg C) :
    M.field a (M.liftMsg π v) = (M.quotient π).field (π.val a) v := by
  have hw : M.field a (M.liftMsg π v) =
      ∑ c, v.val c * (M.within π c).expect (M.kernel a) := by
    rw [← M.split_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hw]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_comm, M.row_eq, M.quotient_row π he]

theorem link_lift (he : M.Equitable π) (u v : Msg C) :
    M.link (M.liftMsg π u) (M.liftMsg π v) = (M.quotient π).link u v := by
  apply (M.split_sum π u.val (fun a => M.field a (M.liftMsg π v))).trans
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg (fun z => u.val c * z)
  exact M.within_const π c _ _ fun a ha => by rw [M.field_lift π he,ha]

def liftAll (v : Children C k) : Children L k := fun i => M.liftMsg π (v i)

theorem star_lift (he : M.Equitable π) (t : ℝ) (a : L) (v : Children C k) :
    M.star t a (M.liftAll π v) = M.splitWeight π
      (fun c => (M.quotient π).star t c v) a := by
  simp only [star,liftAll,M.field_lift π he,splitWeight,M.quotient_degree π he]
  change _ = M.prior.weight a * (((M.coarsePrior π).weight (π.val a) * _ * _) / _)
  have hp := M.coarse_pos π (π.val a)
  field_simp

theorem mass_lift (he : M.Equitable π) (t : ℝ) (v : Children C k) :
    M.mass t (M.liftAll π v) = (M.quotient π).mass t v := by
  simp only [mass,M.star_lift π he,M.split_total]

theorem root_lift (he : M.Equitable π) (t : ℝ) (v : Children C k) :
    M.root t (M.liftAll π v) = M.liftMsg π ((M.quotient π).root t v) := by
  apply Subtype.ext
  funext a
  simp only [root,liftMsg,M.mass_lift π he,M.star_lift π he,splitWeight]
  ring

def liftLaw (ν : Law C) : Law L :=
  ⟨Measure.map (M.liftMsg π) ν.toMeasure,
    ⟨by rw [Measure.map_apply (M.lift_cont π).measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩

theorem lift_integral (ν : Law C) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂(M.liftLaw π ν).toMeasure = ∫ v, f (M.liftMsg π v) ∂ν.toMeasure :=
  integral_map (M.lift_cont π).measurable.aemeasurable hf.aestronglyMeasurable

theorem lift_prior {ν : Law C} (hm : (M.quotient π).HasPrior ν) :
    M.HasPrior (M.liftLaw π ν) := by
  intro a
  rw [M.lift_integral π ν (coord_cont a)]
  simp only [liftMsg,splitWeight,integral_const_mul,integral_div,hm _]
  rw [show (M.quotient π).prior = M.coarsePrior π from rfl,
    div_self (M.coarse_pos π _).ne',mul_one]

theorem draws_lift (ν : Law C) :
    draws (M.liftLaw π ν) k = Measure.map (M.liftAll π) (draws ν k) := by
  symm
  exact Measure.pi_map_pi (μ := fun _ : Fin k => ν.toMeasure)
    (f := fun _ => M.liftMsg π) fun _ => (M.lift_cont π).measurable.aemeasurable

theorem lift_all_integral (ν : Law C) {f : Children L k → ℝ} (hf : Continuous f) :
    ∫ v, f v ∂draws (M.liftLaw π ν) k = ∫ v, f (M.liftAll π v) ∂draws ν k := by
  have hc : Continuous (M.liftAll (k := k) π) :=
    continuous_pi fun i => (M.lift_cont π).comp (continuous_apply i)
  rw [M.draws_lift π,integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]

end SBM
end Visibility
