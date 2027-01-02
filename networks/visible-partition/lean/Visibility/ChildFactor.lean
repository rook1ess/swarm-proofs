module
public import Visibility.CommonTilt

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable [Nonempty L] {ρ A : ℝ}


open SBM

def childMass (t : ℝ) (u : Msg L) (y : Y) :=
  M.mass t (single u)*W.weight y (M.root t (single u))/floorWeight W y

theorem child_mass_pos (t : ℝ) (u : Msg L) (y : Y) : 0 < childMass M W t u y :=
  div_pos (mul_pos (M.mass_pos _ _) (W.weight_pos _ _)) (floor_positive W y)

omit [Nonempty L] in
theorem child_type (t : ℝ) (u : Msg L) (y : Y) (a : L) :
    childMass M W t u y*(W.message M t (single u) y).val a =
      childWeight M W t y a*M.field a u := by
  rw [childMass,Side.message,childWeight,div_mul_eq_mul_div,mul_assoc _ (W.weight _ _),
    W.bayes,mul_left_comm,M.root_weight]
  simp only [SBM.star,SBM.single,SBM.w,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one]
  ring

theorem child_factor (t : ℝ) (u v : Msg L) (y : Y) :
    (childGram M W t y).link u v = childMass M W t u y *
      M.link (W.message M t (single u) y) v := by
  rw [childGram,gram_link,SBM.link,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc,child_type];rfl

omit [Nonempty L] in
theorem probe_factor (N : SBM L) (hm : M.HasPrior μ) (u x : Msg L)
    {a : ℝ} (ha : 0 < a) (he : ∀ v, N.link u v = a*M.link x v) :
    N.probe μ u = Λ a + a*M.probe μ x + a*log a*(linearTest M.degree x-1) := by
  have h₀ : Integrable (fun _ : Msg L => Λ a) μ.toMeasure := integrable_const _
  have h₁ : Integrable (fun v => a*Λ (M.link x v)) μ.toMeasure :=
    (compact_int (M.log_link_cont _)).const_mul _
  have h₂ : Integrable (fun v => a*log a*(M.link x v-1)) μ.toMeasure :=
    (compact_int ((M.link_cont_right _).sub continuous_const)).const_mul _
  unfold probe
  simp only [he,Λ_mul ha (M.link_pos _ _)]
  have h₃ : Integrable (fun v => Λ a+a*Λ (M.link x v)) μ.toMeasure := h₀.add h₁
  rw [integral_add h₃ h₂,integral_add h₀ h₁,integral_const_mul,integral_const_mul,
    integral_sub (compact_int (M.link_cont_right _)) (integrable_const _),M.link_mean hm]
  simp

theorem child_probe (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (t : ℝ) (u : Msg L) (y : Y) :
    probeGap (childGram M W t y) μ ν u =
      childMass M W t u y*probeGap M μ ν (W.message M t (single u) y) := by
  let N := childGram M W t y
  have he v := child_factor M W t u v y
  change N.probe ν u-N.probe μ u = _
  rw [probe_factor M N hn _ _ (child_mass_pos M W t u y) he,
      probe_factor M N hm _ _ (child_mass_pos M W t u y) he]
  simp only [probeGap,ContinuousMap.coe_mk]
  ring

end Ordered
end Visibility
