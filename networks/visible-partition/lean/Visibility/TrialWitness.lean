module
public import Visibility.TrialBounds

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net.Experiment

theorem late_start {s : ℝ} (hs : s < 1) (q j : ℕ) :
    ∃ k, s < (Experiment.mk q j k 0).s := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/(1-s))
  refine ⟨k,?_⟩
  have hd := sub_pos.mpr hs
  have he := (div_lt_iff₀ hd).mp hk
  simp only [Experiment.s,w,Nat.cast_succ]
  rw [lt_div_iff₀ (by positivity)]
  linarith

end Net.Experiment

namespace SBM
open Net
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) {j q : ℕ} {t : ℝ}

theorem in_merge (π : Grouping L C) (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    M ∈ mergeSet π t := by
  have he := M.classes_equitable π ht (M.left_max ht).1 hl
  exact ⟨he,(M.left_test π ht he).mpr (fun a b h => (hl a b).mp h)⟩

theorem test_witness (N : SBM (Fin q)) (π : Grouping (Fin q) (Fin (j+1)))
    (hl : N.Classes π (N.leftLaw 1).val) :
    ∃ E : Experiment, E.claim = j+1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1-prob (N.law n 1) (E.test n) ≤ ε := by
  obtain ⟨v,_,hv,h⟩ := N.left_stable zero_lt_one
  obtain ⟨k,hk⟩ := Experiment.late_start hv q j
  let E := Experiment.mk q j k 0
  have hs : N.Classes π (N.leftLaw E.s).val := by
    intro a b
    change _ ↔ (N.leftRel E.s).r a b
    rw [(h E.s hk E.s_lt).1]
    exact hl a b
  obtain ⟨T,hT,hp⟩ := N.power E.width_pos E.s_pos π hs
  obtain ⟨i,hi⟩ := tolerance_small hT
  let E' := Experiment.mk q j k i
  refine ⟨E',rfl,fun ε hε => ?_⟩
  exact N.test_power E' (hp _ hi) hε

theorem some_test (N : SBM (Fin q)) (π : Grouping (Fin q) (Fin j))
    (hl : N.Classes π (N.leftLaw 1).val) :
    ∃ E : Experiment, E.claim = j ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1-prob (N.law n 1) (E.test n) ≤ ε := by
  cases j with
  | zero =>
    obtain ⟨a⟩ := N.inhabited
    exact Fin.elim0 (π.val a)
  | succ j => exact test_witness N π hl

theorem enters_box :
    ∀ᶠ r : ℕ in atTop, M ∈ box L (tolerance r) (r+1) := by
  have : Nonempty L := M.inhabited
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ M.prior.weight Finset.univ_nonempty
  obtain ⟨d,b,hd,_,hw⟩ := M.two_sided_bound
  obtain ⟨i,hi⟩ := tolerance_small (lt_min hd (M.full a))
  filter_upwards [eventually_ge_atTop i,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with r hr hb
  have ht : tolerance r ≤ tolerance i :=
    one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hr) le_rfl)
  have ht' := ht.trans hi
  exact ⟨fun c => (ht'.trans (min_le_right _ _)).trans (ha c (Finset.mem_univ _)),
    fun c e => ⟨(ht'.trans (min_le_left _ _)).trans (hw c e).1,
      (hw c e).2.trans (le_trans hb (by simp))⟩⟩

end SBM
end Visibility
