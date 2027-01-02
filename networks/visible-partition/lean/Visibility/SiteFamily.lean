module
public import Visibility.SignalFamily

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


variable {X : Type*} [TopologicalSpace X] {R C : ℝ}

omit [DecidableEq L] in
theorem bp_family {F : X → C(Msg L,ℝ)} {g : X → AllLaws L R}
    (hf : Continuous F) (hg : Continuous g) :
    Continuous (fun x => M.bpValue (g x).1.val (g x).2 (F x)) := by
  obtain ⟨b,_,hu⟩ := M.bound
  rw [continuous_iff_continuousAt]
  intro x
  have he := ((M.bpValue_cont R (F x)).comp hg).tendsto x
  have hs := (((continuous_subtype_val.comp (continuous_fst.comp hg)).mul
    (continuous_const (y := b))).rexp.tendsto x).mul
      ((hf.tendsto x).sub_const (F x)).norm
  rw [sub_self,norm_zero,mul_zero] at hs
  have h : Tendsto (fun y => M.bpValue (g y).1.val (g y).2 (F y-F x)) (𝓝 x) (𝓝 0) :=
    squeeze_zero_norm (fun y => by
      rw [Real.norm_eq_abs]
      exact M.bpSize (g y).1.property.1 hu _ _) hs
  have h' := h.add he
  rw [zero_add] at h'
  apply h'.congr
  intro y
  dsimp only [Function.comp_apply]
  rw [← value_add M (g y).1.property.1,sub_add_cancel]

abbrev SiteIndex (L : Type*) [Fintype L] (R C : ℝ) :=
  Set.Icc (0:ℝ) R × Signals L C

def siteFamily (R C : ℝ) (x : SiteIndex L R C × Law L) :=
  M.potential x.1.1.val x.2 -
    M.bpValue x.1.1.val x.2 (signalFamily L C x.1.2)

omit [DecidableEq L] in
theorem site_family_cont (R C : ℝ) : Continuous (siteFamily M R C) := by
  let g := fun x : SiteIndex L R C × Law L => (x.1.1,x.2)
  have hg : Continuous g := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  exact ((M.all_value_cont R).comp hg).sub
    (bp_family M ((signalFamily L C).continuous.comp
      (continuous_snd.comp continuous_fst)) hg)

omit [DecidableEq L] in
theorem site_value (ht : t ∈ Set.Icc (0:ℝ) R) (hW : MarkFlow.MomentBound W C) (μ : Law L) :
    W.adjustedPotential M t μ =
      siteFamily M R C ((⟨t,ht⟩,W.signalPoint hW),μ) + W.offset M := by
  rw [adjustedPotential,adjustedSite,siteFamily,SBM.potential,W.signal_instance]
  ring

end Side
end Visibility
