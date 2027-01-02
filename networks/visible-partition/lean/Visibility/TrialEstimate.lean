module
public import Visibility.BlockEstimate
public import Visibility.EstimateTransport

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Net Holdout RecoveryFit
namespace Net.Experiment
variable (E : Experiment) {n : ℕ}

/-- A graph-only proposed fit. Inactive experiments never win the
selection on the event used in the consistency argument. -/
def proposal : Procedure := fun n g =>
  if h : 0 < E.batch n then
    have : NeZero (E.batch n) := ⟨h.ne'⟩
    E.blockEstimate (E.batch n) (prefixGraph (E.fits n) g)
  else ⟨E.claim,fun _ => 0,fun _ _ => 0⟩

theorem proposal_size (g : Graph n) : (E.proposal n g).size = E.claim := by
  unfold proposal
  split
  · exact infer_size _ _ _
  · rfl

theorem batch_fit {C : Type*} [Fintype C] (Q : SBM C) {R : ℝ}
    (hn : 0 < E.batch n) [NeZero (E.batch n)] (g : Graph n)
    (h : Fits Q 1 (E.blockEstimate (E.batch n) (prefixGraph (E.fits n) g)) (E.batch n) R) :
    Fits Q 1 (E.proposal n g) n (Real.sqrt (↑(2*(E.w+2):ℕ):ℝ)*R) := by
  rw [proposal,dite_eq_left hn]
  have hw := Nat.le_mul_of_pos_right (E.w+2) hn
  have hh := E.slack n
  rw [E.size_eq] at hh
  apply h.resize
  rw [Nat.mul_assoc]
  omega

end Net.Experiment

namespace Net
def rawEstimate : Procedure := fun n g => (decode (pick g)).proposal n g

theorem raw_size {n : ℕ} (g : Graph n) : (rawEstimate n g).size = estimate n g :=
  (decode (pick g)).proposal_size g
end Net

namespace SBM
variable {q : ℕ} {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (E : Experiment) {ε t : ℝ}

theorem trial_tight (N : SBM (Fin q)) (π : Grouping (Fin q) (Fin E.claim))
    (hl : N.Classes π (N.leftLaw 1).val) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n in atTop,
      prob (N.law n 1) (fun g => E.test n g ∧ ¬ Fits (N.quotient π) 1 (E.proposal n g) n R) ≤ ε := by
  obtain ⟨_,b,_,_,hu⟩ := N.two_sided_bound
  have hd : 0 < ε^2/E.factor b := div_pos (by positivity) (E.factor_pos b)
  obtain ⟨R,hR,h⟩ := N.block_tight E π hl hd
  refine ⟨Real.sqrt (↑(2*(E.w+2):ℕ):ℝ)*R,by positivity,?_⟩
  filter_upwards [E.large (b := b),E.batch_large.eventually h] with n hn he
  have : NeZero (E.batch n) := ⟨hn.1.ne'⟩
  let A := fun z : Sample (E.size (E.batch n)) (Fin q) => E.checkBlock (E.batch n) z.2 ∧
    ¬ Fits (N.quotient π) 1 (E.blockEstimate (E.batch n) z.2) (E.batch n) R
  have hx := N.prefix_control (E.fits n) _ (E.slack n) hn.2.1
    (fun c l => (hu c l).2) hn.2.2 A
  have hs : prob (N.joint n 1) (fun z => A (prefixSample (E.fits n) z)) ≤ ε :=
    le_of_sq_le_sq (hx.trans
      ((mul_le_mul_of_nonneg_left (@he inferInstance) (E.factor_pos b).le).trans_eq
        (mul_div_cancel₀ _ (E.factor_pos b).ne'))) hε.le
  rw [prob,← N.marginal]
  apply le_trans _ hs
  apply prob_mono
  intro z hz
  exact ⟨(E.test_eq hn.1 _).mp hz.1,fun h => hz.2 (E.batch_fit _ hn.1 _ h)⟩

theorem trial_rate (π : Grouping L C) (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (hε : 0 < ε) : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n in atTop,
      prob (M.law n t) (fun g => E.claim = Fintype.card C ∧ E.test n g ∧
        ¬ Fits (M.quotient π) t (E.proposal n g) n R) ≤ ε := by
  by_cases he : E.claim = Fintype.card C
  · let u := Fintype.equivFinOfCardEq (α := C) he.symm
    let e := Fintype.equivFin L
    have hρ : M.Classes (renameClasses u π) (M.leftLaw t).val :=
      fun a i => u.injective.eq_iff.trans (hl a i)
    obtain ⟨R,hR,h⟩ := trial_tight E _ _ (M.effective_classes e ht _ hρ) hε
    refine ⟨R,hR,?_⟩
    filter_upwards [h] with n hn
    rw [← M.effective_graph e ht]
    exact (prob_mono _ (fun g hg => ⟨hg.2.1,fun h' => hg.2.2 (M.move_fit π e u ht h')⟩)).trans hn
  · exact ⟨0,le_rfl,Eventually.of_forall fun n => by unfold prob hit; simpa [he] using hε.le⟩

end SBM
end Visibility
