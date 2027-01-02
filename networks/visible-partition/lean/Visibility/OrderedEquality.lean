module
public import Visibility.Contact
public import Visibility.Coarsest

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Astra.Binary

theorem strict_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Λ y + Real.log y * (x-y) ≤ Λ x ∧
      (Λ y + Real.log y * (x-y) = Λ x → x = y) := by
  have hr := Λ_remainder hx hy
  change Λ x - Λ y - Real.log y * (x-y) = y * Λ (x/y) at hr
  refine ⟨by linarith [mul_nonneg hy.le (Λ_nonneg (div_pos hx hy))],fun he => ?_⟩
  have hz : y * Λ (x/y) = 0 := by linarith
  exact (div_eq_one_iff_eq hy.ne').mp
    (Λ_eq (div_pos hx hy) ((mul_eq_zero.mp hz).resolve_left hy.ne'))

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {t : ℝ}

def logT (u z y : Msg L) :=
  Λ (M.link u z) + Real.log (M.link u z) * (M.link u y - M.link u z)

theorem logT_linear (u z : Msg L) :
    ∃ c, M.logT u z = linearTest c := by
  let x := M.link u z
  refine ⟨fun a => Real.log x * M.field a u + (Λ x - Real.log x * x),?_⟩
  funext y
  rw [linear_combo,M.link_linear,M.link_comm y u]
  unfold logT x
  ring

theorem logT_touch (u z : Msg L) : M.logT u z z = Λ (M.link u z) := by simp [logT]

theorem logT_bound (u z y : Msg L) : M.logT u z y ≤ Λ (M.link u y) :=
  (strict_log (M.link_pos _ _) (M.link_pos _ _)).1

theorem ordered_probe (h : Astra.Refines μ ν) (u : Msg L) :
    M.probe μ u ≤ M.probe ν u := by
  refine h _ ⟨M.log_link_cont u,fun z => ?_⟩
  obtain ⟨c,hc⟩ := M.logT_linear u z
  exact ⟨c,hc ▸ M.logT_touch _ _,fun y => by rw [← hc]; exact M.logT_bound _ _ _⟩

theorem H_mono (h : Astra.Refines μ ν) : M.H μ ≤ M.H ν := by
  rw [M.H_coupling,M.H_coupling]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (M.coupling_mono h μ).trans ((M.coupling_comm ν μ).le.trans (M.coupling_mono h ν))

theorem probe_eq (h : Astra.Refines μ ν) (he : M.H μ = M.H ν)
    (u : Msg L) (hu : u ∈ ν.toMeasure.support) : M.probe μ u = M.probe ν u := by
  have hf := M.coupling_mono h μ
  rw [M.H_coupling,M.H_coupling] at he
  have hi : ∫ v, M.probe ν v - M.probe μ v ∂ν.toMeasure = 0 := by
    rw [integral_sub (compact_int (M.probe_cont ν)) (compact_int (M.probe_cont μ))]
    change M.coupling ν ν - M.coupling ν μ = 0
    linarith [M.coupling_mono h ν,M.coupling_comm ν μ]
  exact (sub_eq_zero.mp (zero_on_support ((M.probe_cont ν).sub (M.probe_cont μ))
    (fun v => sub_nonneg.mpr (M.ordered_probe h v)) hi hu)).symm

def linkFlat (u : Msg L) (he : M.probe μ u = M.probe ν u) : FlatTest μ ν where
  f v := Λ (M.link u v)
  T := M.logT u
  cont := by
    have hc := M.link_cont_right u
    have hl := hc.log fun v => (M.link_pos _ _).ne'
    exact ((M.log_link_cont u).comp continuous_fst).add
      ((hl.comp continuous_fst).mul ((hc.comp continuous_snd).sub (hc.comp continuous_fst)))
  lin := M.logT_linear u
  touch := M.logT_touch u
  bound := M.logT_bound u
  eq := he

theorem same_field_contact (ht : 0 < t) (hn : M.Fixed t ν) (h : Astra.Refines μ ν)
    (he : M.H μ = M.H ν) {y : Msg L} (hy : y ∈ ν.toMeasure.support) :
    ∃ z ∈ μ.toMeasure.support, ∀ a, M.field a y = M.field a z := by
  obtain ⟨z,hz,H⟩ := common_contact h hy
  have heq (u : Msg L) (hu : u ∈ ν.toMeasure.support) : M.link u y = M.link u z :=
    (strict_log (M.link_pos _ _) (M.link_pos _ _)).2
      (H (M.linkFlat _ (M.probe_eq h he u hu)))
  obtain ⟨m,π,hπ⟩ := M.classes_exist ν
  let c := fun a => M.field a y - M.field a z
  have hc : NullDir ν c := by
    intro u hu
    unfold c
    rw [linear_diff,M.link_linear,M.link_linear,heq u hu,sub_self]
  have hh := M.null_class π ht hn hπ hc
  refine ⟨z,hz,fun a => sub_eq_zero.mp ?_⟩
  have ha : (M.coarsePrior π).weight (π.val a) * c a = 0 := by
    rw [← hh (π.val a),coarsePrior,Finset.sum_mul,classMean]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hba : π.val b = π.val a
    · have h' := (hπ _ _).mp hba
      unfold c
      rw [h' _ hy,M.same_mono h h' _ hz]
    · simp [part,hba]
  exact (mul_eq_zero.mp ha).resolve_left (M.coarse_pos π _).ne'

/-- Equality of H along convex order precludes any additional visible class.
Only the more informative law needs to be fixed. -/
theorem ordered_relation_eq (ht : 0 < t) (hn : M.Fixed t ν) (h : Astra.Refines μ ν)
    (he : M.H μ = M.H ν) : M.relation μ = M.relation ν := by
  apply Setoid.ext
  intro a b
  refine ⟨fun hab y hy => ?_,M.same_mono h⟩
  obtain ⟨z,hz,he'⟩ := M.same_field_contact ht hn h he hy
  exact (he' a).trans ((hab z hz).trans (he' b).symm)

end SBM
end Visibility
