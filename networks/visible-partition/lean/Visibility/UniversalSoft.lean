module
public import Visibility.TrialSoft

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Net
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq L]
    (M : SBM L) (π : Grouping L C) {a i : L} {t : ℝ}

omit [DecidableEq L] in
theorem pick_good (hl : M.Classes π (M.leftLaw 1).val) :
    ∃ B, Vanishes (fun n => M.joint n 1)
      (fun _ z => ¬ caught (Fintype.card C) B z.2) := by
  obtain ⟨B,hB⟩ := M.count_tight π zero_lt_one hl
  refine ⟨B,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hB _ (half_pos hε)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prob_nonneg _ _)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact le_trans (le_of_eq (M.marginal n 1 (hit (fun g => ¬ caught (Fintype.card C) B g)))) hn

omit [Fintype L] [DecidableEq L] in
theorem score_ext {n : ℕ} (f : L → ℝ) (z : Sample n L) {X Y : Score n} (he : X z.2 = Y z.2) :
    correlation f X z = correlation f Y z := by
  simp only [correlation,signedSum,he]

theorem selected_score {n : ℕ} (g : Graph n) :
    softLabels n g = (decode (pick g)).score n g := rfl

omit [Fintype L] [DecidableEq L] in
theorem guarded_eq {n j : ℕ} (f : L → ℝ) (E : Experiment) (z : Sample n L)
    (he : E.claim = j ∧ E.test n z.2) :
    E.guarded j f n z = correlation f (E.score n) z := ite_eq_left he

omit [Fintype L] [DecidableEq L] in
theorem caught_corr {n j B : ℕ} (f : L → ℝ) (z : Sample n L) (h : caught j B z.2) :
    (decode (pick z.2)).guarded j f n z = correlation f (softLabels n) z :=
  (guarded_eq f (decode (pick z.2)) z h.2).trans
    (score_ext f z (X := (decode (pick z.2)).score n) (Y := softLabels n)
      (selected_score z.2).symm)

theorem event_subset {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {P : ∀ n, FiniteLaw (Ω n)}
    {A B : ∀ n, Ω n → Prop} (h : Vanishes P A) (he : ∀ n z, B n z → A n z) : Vanishes P B := by
  unfold Vanishes at *
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => prob_nonneg _ _) (fun n => prob_mono _ (he n))

theorem event_union {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {P : ∀ n, FiniteLaw (Ω n)}
    {A B : ∀ n, Ω n → Prop} (ha : Vanishes P A) (hb : Vanishes P B) :
    Vanishes P (fun n z => A n z ∨ B n z) := by
  unfold Vanishes at *
  have ht := ha.add hb
  rw [zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => prob_nonneg _ _) (fun n => prob_union _ _ _)

theorem transfer_finite {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {P : ∀ n, FiniteLaw (Ω n)}
    {G : ∀ n, Ω n → ℝ} (F : ℕ → ∀ n, Ω n → ℝ) {Bad : ∀ n, Ω n → Prop}
    (hB : Vanishes P Bad) (B : ℕ) (hF : ∀ i, Away P (F i))
    (he : ∀ n z, ¬ Bad n z → ∃ i ≤ B, F i n z = G n z) : Away P G := by
  classical
  obtain ⟨δ,hδ,h⟩ := away_all (P := P) (Finset.range (B+1)) (F := F) (fun r _ => hF r)
  refine ⟨δ,hδ,?_⟩
  refine event_subset (event_union hB h) ?_
  intro n z hz
  by_cases hc : Bad n z
  · exact Or.inl hc
  obtain ⟨i,hi,hg⟩ := he n z hc
  exact Or.inr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),fun hx => hz (hx.trans_eq hg)⟩

theorem score_contrast (hl : M.Classes π (M.leftLaw 1).val) (hai : π.val a ≠ π.val i) :
    Away (fun n => M.joint n 1)
      (fun n => correlation (M.contrast a i) (softLabels n)) := by
  obtain ⟨B,hB⟩ := M.pick_good π hl
  refine transfer_finite (fun r => (decode r).guarded (Fintype.card C) (M.contrast a i))
    hB B (fun r => M.guarded_away (decode r) π hl hai) ?_
  intro n z hz
  have hc := not_not.mp hz
  exact ⟨pick z.2,hc.1,caught_corr _ _ hc⟩

theorem soft_pair (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (hai : π.val a ≠ π.val i) :
    Away (fun n => M.joint n t) (fun n => labelGap a i (softLabels n)) := by
  let e := Equiv.refl L
  let N := M.effective e ht
  have hc : N.Classes π (N.leftLaw 1).val := M.effective_classes e ht π hl
  have hs := (N.score_contrast π hc hai).transfer (N.gap_lln 1 a i softLabels)
  obtain ⟨δ,hδ,h⟩ := hs
  refine ⟨δ,hδ,?_⟩
  have he (n) : prob (N.joint n 1) (fun z => ¬ δ < labelGap a i (softLabels n) z) =
      prob (M.joint n t) (fun z => ¬ δ < labelGap a i (softLabels n) z) := by
    unfold N
    rw [effective_prob,one_mul]
    rfl
  exact Tendsto.congr he h

/-- The score is a single deterministic function of the numbered graph.
With one fixed positive margin it separates every pair of original labels
that belong to different left classes, simultaneously. -/
theorem universal_soft (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    ∃ ε : ℝ, 0 < ε ∧ Vanishes (fun n => M.joint n t)
      (fun n z => ∃ a i, π.val a ≠ π.val i ∧ ¬ ε < labelGap a i (softLabels n) z) := by
  classical
  let S := Finset.univ.filter fun p : L × L => π.val p.1 ≠ π.val p.2
  obtain ⟨ε,hε,h⟩ := away_all (P := fun n => M.joint n t) S
    (F := fun p n => labelGap p.1 p.2 (softLabels n))
    (fun p hp => M.soft_pair π ht hl (Finset.mem_filter.mp hp).2)
  refine ⟨ε,hε,?_⟩
  simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and,Prod.exists] using h

end SBM
end Visibility
