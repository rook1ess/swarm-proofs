module
public import Visibility.TrialEstimate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Net
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C] {t : ℝ}

/-- Boundedness in probability at the parametric scale. Estimates of the
wrong dimension fail Fits for every finite R. -/
def RootConsistent (M : SBM L) (T : Procedure) (Q : SBM C) (t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n in atTop,
    prob (M.law n t) (fun g => ¬ Fits Q t (T n g) n R) ≤ ε

namespace SBM
variable (M : SBM L) (π : Grouping L C)

theorem selected_fit (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    RootConsistent M rawEstimate (M.quotient π) t := by
  intro ε hε
  obtain ⟨B,hB⟩ := M.count_tight π ht hl
  let δ := ε/2/(↑(B+1:ℕ):ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  let F := fun i : Fin (B+1) => decode i.val
  choose R hR h using fun i : Fin (B+1) => M.trial_rate (F i) π ht hl hδ
  let S := ∑ i, R i
  have hs (i) : R i ≤ S := Finset.single_le_sum (f := R) (fun j _ => hR j) (Finset.mem_univ i)
  refine ⟨S,Finset.sum_nonneg fun i _ => hR i,?_⟩
  filter_upwards [hB _ (half_pos hε),eventually_all.mpr h] with n hn ha
  let A := fun (i : Fin (B+1)) (g : Graph n) =>
    (F i).claim = Fintype.card C ∧ (F i).test n g ∧
      ¬ Fits (M.quotient π) t ((F i).proposal n g) n (R i)
  let W := fun g : Graph n => ¬ caught (Fintype.card C) B g
  have he : prob (M.law n t) (fun g => ∃ i, A i g) ≤ ε/2 := by
    apply (any_bound _ A ha).trans_eq
    rw [Fintype.card_fin]
    exact mul_div_cancel₀ _ (by positivity)
  apply le_trans _ ((prob_union (M.law n t) W (fun g => ∃ i, A i g)).trans
    ((add_le_add hn he).trans_eq (add_halves ε)))
  apply prob_mono
  intro g hg
  by_cases hc : caught (Fintype.card C) B g
  · let i : Fin (B+1) := ⟨pick g,Nat.lt_succ_of_le hc.1⟩
    exact Or.inr ⟨i,hc.2.1,hc.2.2,fun hf => hg (hf.mono (hs i))⟩
  · exact Or.inl hc

end SBM

omit [DecidableEq C] in
theorem RootConsistent.dimension {M : SBM L} {T : Procedure} {Q : SBM C}
    (h : RootConsistent M T Q t) :
    Tendsto (fun n => prob (M.law n t) (fun g => (T n g).size = Fintype.card C)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,_,hR⟩ := h _ (half_pos hε)
  filter_upwards [hR] with n hn
  let A := fun g => (T n g).size = Fintype.card C
  have he := (prob_mono (M.law n t) (A := fun g => ¬ A g)
    (B := fun g => ¬ Fits Q t (T n g) n R) fun _ h hc => h hc.size_eq).trans hn
  rw [prob_compl] at he
  change dist (prob (M.law n t) A) 1 < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [prob_le (M.law n t) A]

end Visibility
