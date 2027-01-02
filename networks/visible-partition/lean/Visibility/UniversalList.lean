module
public import Visibility.NetProposals

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Net Pin
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {j : ℕ}

omit [DecidableEq L] in
theorem cell_prob {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : SBM L, (∀ i j, N.kernel i j ≤ n) → M.cell n = N.cell n →
      ∀ A : Sample n L → Prop, |prob (M.joint n 1) A - prob (N.joint n 1) A| ≤ ε := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  filter_upwards [mesh_limit (changeFactor L (b+1) 1 1) hε,
    small_eventually zero_lt_one (show 1 ≤ b+1 by linarith),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with n ha hn hu
  intro N he h A
  have hb' : b ≤ (n:ℝ) := hu
  have hk := hb.trans hb'
  have hc := M.cell_close N hk (fun i j => (hw i j).2.trans hb') he h
  have hm (i j) : M.kernel i j ≤ b+1 := by linarith [(hw i j).2]
  have hN (i j) : N.kernel i j ≤ b+1 := by
    have hle : 1/(n:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hk)
    linarith [(hw i j).2,(abs_le.mp (hc.2 i j)).1]
  exact (M.prob_change N hn.1 hn.2 hm hN (by positivity) hc A).trans ha

theorem grid_fine {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, r/2 + 2*(1/(n:ℝ)^2) ≤ r := by
  filter_upwards [mesh_limit 2 (half_pos hr),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with n hn hh
  have he : 0 ≤ 2*(1/(n:ℝ)^2) := by positivity
  linarith [le_mul_of_one_le_left he (show 1 ≤ (n:ℝ) from hh)]

/-- No prior or kernel is used by the proposal list. For each fixed
hypothesis on the label count its cardinality is polynomial in n. -/
theorem net_pack (π : Grouping L (Fin j)) (hl : M.Classes π (M.leftLaw 1).val) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      1 - prob (M.joint n 1) (M.packEvent j d (proposals L j)) ≤ ε := by
  obtain ⟨r,hr,h⟩ := M.training_pack π hl
  obtain ⟨k,hk⟩ := tolerance_small hr
  obtain ⟨b,hb,hu⟩ := M.bound
  refine ⟨tolerance k/2,half_pos (tolerance_pos k),fun ε hε => ?_⟩
  obtain ⟨i,hi⟩ := tolerance_small (half_pos hε)
  filter_upwards [h _ (tolerance_pos i),M.cell_prob (half_pos hε),grid_fine (tolerance_pos k),
    eventually_gt_atTop k,eventually_gt_atTop i,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with n hn hg hf hkn hin hbn
  intro inst
  let k' : Fin n := ⟨k,hkn⟩
  let i' : Fin n := ⟨i,hin⟩
  have hm (a c) : M.kernel a c ≤ n := (hu a c).trans hbn
  obtain ⟨U,hU⟩ := @hn inst
  have he : ∃ V, available j (M.cell n) k' i' V := by
    refine ⟨U,M,hm,rfl,le_trans (sub_le_sub_left ?_ _) hU⟩
    apply prob_mono
    rintro z ⟨w,hw⟩
    exact ⟨w,M.pack_mono hk hw⟩
  obtain ⟨N,hN,hc,hV⟩ := Net.select_ok _ _ _ he
  have hm' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let V := Net.select j (M.cell n) k' i'
  let A := N.packEvent j (tolerance k) V
  have hc' := M.cell_close N hm' hm hN hc.symm
  have hl' := prob_mono (M.joint n 1) (proposals_include (j := j) (M.cell n) k' i'
    M N (tolerance k/2) _ hc' hf)
  change prob (M.joint n 1) A ≤ _ at hl'
  change 1 - prob (N.joint n 1) A ≤ tolerance i at hV
  linarith only [hV,hi,hl',(abs_le.mp (hg N hN hc.symm A)).1]

end SBM
end Visibility
