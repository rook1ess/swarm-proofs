module
public import Visibility.Separation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {t : ℝ}

omit [DecidableEq L] in
theorem isolate_away (ht : 0 < t) (f : L → ℝ) (he : M.isoLimit f t ≠ 0) :
    Away (fun n => M.joint n t) (fun n => correlation f (isolate n)) := by
  obtain ⟨B,hB,hf⟩ := bounded f
  obtain ⟨K,hK⟩ := M.variance_linear ht (show 0 ≤ 4*B by positivity)
    _ (isolate_changes hB.le hf)
  let ε := |M.isoLimit f t|/3
  have hp : 0 < ε := by unfold ε; positivity
  have hh : 2*ε < |M.isoLimit f t| := by
    unfold ε
    linarith [abs_pos.mpr he]
  refine ⟨ε,hp,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_natCast_atTop_atTop.const_div_atTop (K/ε^2))
    (Eventually.of_forall fun _ => prob_nonneg _ _)
  filter_upwards [hK,(M.iso_limit ht f).abs.eventually_const_lt hh,
    eventually_gt_atTop (0:ℕ)] with n hn hm hn'
  have hnp := Nat.cast_pos (α := ℝ) |>.mpr hn'
  apply (bad_signed _ _ hnp hp hm.le).trans
  apply (div_le_div_of_nonneg_right hn (sq_nonneg _)).trans_eq
  field_simp

theorem isolate_pair (ht : 0 < t) {a b : L} (h : M.degree a ≠ M.degree b) :
    Away (fun n => M.joint n t) (fun n => labelGap a b (isolate n)) := by
  rw [away_congr (M.gap_lln t a b isolate)]
  apply M.isolate_away ht
  simp only [isoLimit,contrast,mul_sub,expect_sub,tag_mean]
  exact sub_ne_zero.mpr (fun he => h (mul_left_cancel₀ ht.ne'
    (neg_injective (Real.exp_injective he))))

/-- A single parameter-free binary score separates every pair of labels with
different expected degree, on the same observed graph and simultaneously. -/
theorem distinct_degrees (ht : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ Vanishes (fun n => M.joint n t)
      (fun n z => ∃ a b, M.degree a ≠ M.degree b ∧ ¬ ε < labelGap a b (isolate n) z) := by
  let S := Finset.univ.filter fun p : L × L => M.degree p.1 ≠ M.degree p.2
  obtain ⟨ε,hε,h⟩ := away_all (P := fun n => M.joint n t) S
    (F := fun p n => labelGap p.1 p.2 (isolate n))
    (fun p hp => M.isolate_pair ht (Finset.mem_filter.mp hp).2)
  refine ⟨ε,hε,?_⟩
  simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and,Prod.exists] using h

theorem simultaneous_by_degree [Fintype C] [DecidableEq C] (π : Grouping L C)
    (hd : M.DegreesSeparate) (hp : M.ByDegree π) (ht : 0 < t) :
    (∃ ε : ℝ, 0 < ε ∧ Vanishes (fun n => M.joint n t)
      (fun n z => ∃ a b, π.val a ≠ π.val b ∧ ¬ ε < labelGap a b (isolate n) z)) ∧
    (∀ a b, π.val a = π.val b → ¬ M.Separates t a b) := by
  refine ⟨?_,fun a b hab => M.no_separation_twins t (hd a b ((hp a b).mp hab))⟩
  unfold ByDegree at hp
  simpa only [Ne,hp] using M.distinct_degrees ht

theorem increasing_of_recovery (R : ℝ → Setoid L)
    (h : ∀ s, 0 < s → ∀ a b, (M.High s (M.contrast a b) ↔ ¬ (R s).r a b)) :
    Increasing R ∧ (Splits R).Finite ∧ (Splits R).ncard ≤ Fintype.card L - 1 := by
  have : Nonempty L := M.inhabited
  have hi : Increasing R := by
    intro s u hs hu a b h'
    by_contra he
    have hv := M.high_mono hs.le (hs.trans hu) hu.le ((h s hs a b).mpr he)
    exact (h u (hs.trans hu) a b).mp hv h'
  exact ⟨hi,split_bound hi⟩

theorem increasing_of_mean (R : ℝ → Setoid L)
    (h : ∀ s, 0 < s → ∀ a b, (M.Mean s (M.contrast a b) ↔ ¬ (R s).r a b)) :
    Increasing R ∧ (Splits R).Finite ∧ (Splits R).ncard ≤ Fintype.card L - 1 := by
  have : Nonempty L := M.inhabited
  have hi : Increasing R := by
    intro s u hs hu a b h'
    by_contra he
    have hv := M.mean_mono hs.le (hs.trans hu) hu.le ((h s hs a b).mpr he)
    exact (h u (hs.trans hu) a b).mp hv h'
  exact ⟨hi,split_bound hi⟩

end SBM
end Visibility
