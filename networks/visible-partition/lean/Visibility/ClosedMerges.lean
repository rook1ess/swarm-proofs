module
public import Visibility.ParamEntropy
public import Visibility.UniformNearby
public import Visibility.MarkTransfer

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C] {t s d b ε : ℝ}

/-- The limiting graph KL density is continuous in all vertex and edge
parameters at each fixed positive density. -/
theorem value_continuous (ht : 0 < t) : Continuous (fun M : SBM L => M.F t) := by
  rw [continuous_iff_continuousAt]
  intro M
  obtain ⟨a,c,ha,hc,hw⟩ := M.two_sided_bound
  let d := min (a/2) 1
  have hd : 0 < d := lt_min (half_pos ha) zero_lt_one
  have hd' : d ≤ 1 := min_le_right _ _
  have hb : 1 ≤ c+1 := by linarith
  let K := entropyFactor L d (c+1) t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := min d (ε/(2*(|K|+1)))
  have hr : 0 < r := lt_min hd (by positivity)
  have ha' : r ≤ d := min_le_left _ _
  have hx : r*(2*(|K|+1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [M.close_eventually hr] with N hN
  have hm (i j) : M.kernel i j ∈ Set.Icc d (c+1) :=
    ⟨by linarith [(hw i j).1,show d ≤ a/2 from min_le_left _ _],by linarith [(hw i j).2]⟩
  have hu (i j) : N.kernel i j ∈ Set.Icc d (c+1) := by
    have he := abs_le.mp (hN.2 i j)
    constructor <;> linarith [(hw i j).1,(hw i j).2,show d ≤ a/2 from min_le_left _ _]
  rw [Real.dist_eq,abs_sub_comm]
  apply (M.F_lipschitz N ht hd hd' hb hm hu hr.le hN).trans_lt
  change K*r < ε
  linarith [mul_le_mul_of_nonneg_right (le_abs_self K) hr.le,mul_nonneg hr.le (abs_nonneg K)]

variable (π : Grouping L C)

def mergeSet (π : Grouping L C) (t : ℝ) :=
  {M : SBM L | M.Equitable π ∧ (M.quotient π).F t = M.F t}

theorem merge_closed (ht : 0 < t) : IsClosed (mergeSet π t) :=
  (equitable_closed π).inter (isClosed_eq ((value_continuous ht).comp (quotient_cont π))
    (value_continuous ht))

theorem merge_compact (hd : 0 < d) (ht : 0 < t) :
    IsCompact (box L d b ∩ mergeSet π t) :=
  (compact_box hd).inter_right (merge_closed π ht)

theorem diff_zero (M : SBM L) (hs : 0 < s) {i j : L} (he : (M.nowRel s).r i j) :
    energy (fun a => M.kernel i a - M.kernel j a) (M.rightLaw s).val = 0 := by
  obtain ⟨m,ρ,hρ⟩ := M.classes_exist (M.rightLaw s).val
  have hg := (hρ i j).mpr he
  apply le_antisymm _ (energy_nonneg _ _)
  apply le_of_not_gt
  intro hp
  obtain ⟨c,hc⟩ := (M.energy_signal ρ hs (M.right_max hs).1 hρ _).mp hp
  apply hc
  simp only [classMean,mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (M.classes_equitable ρ hs (M.right_max hs).1 hρ i j hg c)

/-- Uniform control of all graph scores at a strictly lower density
for models admitting a fixed equitable, value-preserving merge at t. -/
theorem merge_invisible (hd : 0 < d) (b : ℝ) (hs : 0 < s) (hst : s < t)
    {i j : L} (he : π.val i = π.val j) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ M ∈ box L d b ∩ mergeSet π t, ∀ X : Score n,
      M.gain s (fun a => M.kernel i a - M.kernel j a) X ≤ ε := by
  have ht := hs.trans hst
  apply compact_invisible (fun M a => M.kernel i a - M.kernel j a) (merge_compact π hd ht) hs
    (fun a => (kernel_cont i a).sub (kernel_cont j a)) _ hε
  intro M hM
  obtain ⟨_,hm,hv⟩ := hM
  have hx := (M.left_test π ht hm).mp hv i j he
  exact M.diff_zero hs (M.now_left hs hst hx)

end SBM
end Visibility
