module
public import Visibility.JointContinuity

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ}

/-- Upper semicontinuity of the correspondence of maximizing fixed points.
A moving lower supporting line suffices to exclude non-maximizers in the limit. -/
theorem near_maximizers (ht : 0 < t) {U : Set (Law L)} (hu : IsOpen U)
    (h : ∀ μ, M.Maximizes t μ → μ ∈ U) :
    ∀ᶠ s in 𝓝 t, ∀ μ, M.Maximizes s μ → μ ∈ U := by
  obtain ⟨η,hη⟩ := M.attained ht.le
  let R := t + 1
  let A := fun z : M.Band R => z.1.val
  let B := fun z : M.Band R => z.2.val
  let line := fun s => M.F t + (s-t) * M.H η
  have ha : Continuous A := continuous_subtype_val.comp continuous_fst
  have hb : Continuous B := continuous_subtype_val.comp continuous_snd
  have hc : Continuous line := by unfold line; fun_prop
  let bad := {z : M.Band R | M.jointUpdate R z = z.2 ∧
    line (A z) ≤ M.jointValue R z ∧ B z ∈ Uᶜ}
  have hd : IsClosed bad :=
    (isClosed_eq (M.joint_update_cont R) continuous_snd).inter
      ((isClosed_le (hc.comp ha) (M.joint_value_cont R)).inter (hu.isClosed_compl.preimage hb))
  have hn : t ∈ (A '' bad)ᶜ := by
    rintro ⟨z,⟨hz,hv,hbad⟩,he⟩
    have hf : M.Fixed (A z) (B z) := (M.iter_eq_iff z.1.property.1 z.2).mp hz
    change M.F t + (A z-t) * M.H η ≤ M.potential (A z) (B z) at hv
    rw [he] at hf hv
    apply hbad
    exact h _ ⟨hf,le_antisymm (M.fixed_le ht.le hf) (by simpa using hv)⟩
  have hneigh := (hd.isCompact.image ha).isClosed.isOpen_compl.mem_nhds hn
  filter_upwards [hneigh,Ioo_mem_nhds ht (show t < R from lt_add_one _)] with s hs hs' μ hm
  by_contra he
  have hz := M.tangent_F hs'.1 ht hη
  rw [← hm.2] at hz
  let z : M.Band R := (⟨s,hs'.1.le,hs'.2.le⟩,⟨μ,hm.1.1⟩)
  exact hs ⟨z,⟨(M.iter_eq_iff z.1.property.1 z.2).mpr hm.1,hz,he⟩,rfl⟩

theorem slope_bounds {s : ℝ} (ht : 0 < t) (hst : t < s)
    {μ ν : Law L} (hm : M.Maximizes t μ) (hn : M.Maximizes s ν) :
    M.H μ ≤ slope M.F t s ∧ slope M.F t s ≤ M.H ν := by
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hst),div_le_iff₀ (sub_pos.mpr hst)]
  exact ⟨by linarith [M.tangent_F (ht.trans hst) ht hm],
    by linarith [M.tangent_F ht (ht.trans hst) hn]⟩

theorem right_derivative (ht : 0 < t) :
    HasDerivWithinAt M.F (M.topH t) (Set.Ici t) t := by
  obtain ⟨μ,hμ,he⟩ := M.top_exists ht.le
  rw [hasDerivWithinAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  have hu := M.near_maximizers ht
    (isOpen_lt M.H_cont (continuous_const (y := M.topH t + ε)))
    (fun ν hν => (M.le_topH ht.le hν).trans_lt (lt_add_of_pos_right _ hε))
  filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with s hs h
  have hst : t < s := lt_of_le_of_ne hs.1 (Ne.symm hs.2)
  obtain ⟨ν,hν⟩ := M.attained (ht.trans hst).le
  have hx : M.H ν < M.topH t + ε := h ν hν
  obtain ⟨hl,hr⟩ := M.slope_bounds ht hst hμ hν
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem left_derivative (ht : 0 < t) {μ : Law L} (hμ : M.Maximizes t μ)
    (hl : ∀ ν, M.Maximizes t ν → M.H μ ≤ M.H ν) :
    HasDerivWithinAt M.F (M.H μ) (Set.Iic t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  have hu := M.near_maximizers ht
    (isOpen_lt (continuous_const (y := M.H μ - ε)) M.H_cont)
    (fun ν hν => (sub_lt_self _ hε).trans_le (hl ν hν))
  filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs h hp
  have hst : s < t := lt_of_le_of_ne hs.1 hs.2
  obtain ⟨ν,hν⟩ := M.attained (le_of_lt (show 0 < s from hp))
  have hx : M.H μ - ε < M.H ν := h ν hν
  obtain ⟨ha,hb⟩ := M.slope_bounds hp hst hν hμ
  rw [slope_comm,Real.dist_eq,abs_lt]
  constructor <;> linarith

def rightSlope (t : ℝ) := derivWithin M.F (Set.Ici t) t

theorem slope_formula (ht : 0 < t) : M.rightSlope t = M.topH t :=
  (M.right_derivative ht).derivWithin (uniqueDiffWithinAt_Ici _)

variable {C : Type*} [Fintype C] [DecidableEq C] (π : Grouping L C)

theorem derivative_test (ht : 0 < t) (he : M.Equitable π) :
    ((M.quotient π).F t = M.F t ∧ (M.quotient π).rightSlope t = M.rightSlope t) ↔
      ∃ μ : Law L, M.Top t μ ∧ M.Collapses π μ := by
  rw [M.slope_formula ht,(M.quotient π).slope_formula ht]
  exact M.value_top_test π ht he

end SBM
end Visibility
