module
public import Visibility.LowDensity
public import Visibility.EffectiveModel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
universe u
variable {L C D : Type u} [Fintype L] [Fintype C] [Fintype D] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {γ t s : ℝ}

theorem trim_quotient (hγ : ∀ a i, γ < M.kernel a i) (a i : C) :
    ((M.trimmed γ hγ).quotient π).kernel a i = (M.quotient π).kernel a i - γ := by
  change (M.within π a).expect (fun x =>
    (M.within π i).expect fun y => M.kernel x y - γ) = _
  simp only [expect_sub,expect_const]
  rfl

def StrictResidual (t : ℝ) :=
  ∀ a b, 16*t*(M.kernel a b - (M.quotient π).kernel (π.val a) (π.val b))^2 <
    (M.quotient π).kernel (π.val a) (π.val b)

theorem stronger_weak (h : M.StrictResidual π t) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ hγ : ∀ a i, γ < M.kernel a i,
      (M.trimmed γ hγ).WeakResidual π (t+γ) := by
  have he (a i : L) :
      ∀ᶠ z : ℝ in 𝓝 0, z < M.kernel a i ∧
        16*(t+z)*(M.kernel a i-(M.quotient π).kernel (π.val a) (π.val i))^2 <
        (M.quotient π).kernel (π.val a) (π.val i) - z := by
    refine (gt_mem_nhds (M.positive a i)).and ?_
    exact (show Continuous (fun z => 16*(t+z)*
      (M.kernel a i-(M.quotient π).kernel (π.val a) (π.val i))^2) by fun_prop).continuousAt.eventually_lt
      (show Continuous (fun z => (M.quotient π).kernel (π.val a) (π.val i) - z)
        by fun_prop).continuousAt (by simpa using h a i)
  have hh := eventually_all.mpr fun a => eventually_all.mpr fun i => he a i
  have hp : ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Set.Ioi 0 := self_mem_nhdsWithin
  obtain ⟨z,hz,hu⟩ := (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨z,hz,fun a i => (hu a i).1,fun a i => ?_⟩
  rw [M.trim_quotient]
  simp only [trimmed,sub_sub_sub_cancel_right]
  exact (hu a i).2.le

theorem strict_information (he : M.Equitable π) (ht : 0 < t) (h : M.StrictResidual π t) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) := by
  obtain ⟨γ,hγ,hg,hw⟩ := M.stronger_weak π h
  have hu := M.trim_shift ht (lt_add_of_pos_right _ hγ) hγ hg
  exact hu.information π ((M.trimmed _ hg).weak_kl π (M.trim_equitable π he hg) (add_pos ht hγ) hw)

theorem strict_parameter {Y : Type*} [MetricSpace Y]
    {F : ∀ (A : Type u) [Fintype A], SBM A → ℝ → Y}
    (hc : Estimable F) (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (h : M.StrictResidual π t) : F L M t = F C (M.quotient π) t :=
  hc.same ht ht (M.strict_information π (M.classes_equitable π ht (M.left_max ht).1 hl) ht h).2.forward

end SBM
end Visibility
