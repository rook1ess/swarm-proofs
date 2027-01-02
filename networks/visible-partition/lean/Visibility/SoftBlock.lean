module
public import Visibility.FreshScores

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Net Holdout
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) (E : Experiment)
    (π : Grouping L (Fin E.claim)) {a i : L} {ε b : ℝ}

theorem held_soft (hl : M.Classes π (M.leftLaw 1).val) (hai : π.val a ≠ π.val i)
    (hb : 1 ≤ b) (hu : ∀ c l, M.kernel c l ≤ b) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ [NeZero m],
      prob (M.splitLaw E.u (E.front m) m) (fun z =>
        E.flag m z.1.2 ∧ ¬ E.amplitude b / 4 < testCorr (M.contrast a i) (E.soft m) z) ≤ ε := by
  obtain ⟨B,hB,hf⟩ := bounded (M.contrast a i)
  let δ := E.amplitude b/4
  have hδ : 0 < δ := div_pos (E.amplitude_pos b) (by norm_num)
  have ht := tendsto_natCast_atTop_atTop.const_div_atTop (4*E.u^2*b^2)
  filter_upwards [M.anchor_separated E π hl (half_pos hε),
    E.front_large.eventually (small_eventually E.u_pos hb),
    E.front_large.eventually (ht.eventually_lt_const hδ),
    (step_zero (2*B)).eventually_lt_const (mul_pos hδ (half_pos hε))] with m h₁ h₂ h₃ h₄
  intro inst
  let P := M.splitLaw E.u (E.front m) m
  let T := testCorr (M.contrast a i) (E.soft m)
  let R := fun z : Sample (E.front m) L =>
    |(M.freshLaw E.u z.1).expect (M.starContrast a i (E.anchor m z.2))|
  let F := fun z : Sample (E.front m) L × Batch L (E.front m) m => |T z - R z.1|
  let A := fun z : Sample (E.front m) L × Batch L (E.front m) m => E.flag m z.1.2 ∧ ¬ δ < T z
  let W := fun z : Sample (E.front m) L =>
    E.flag m z.2 ∧ ¬ M.Separated π E.spacing (E.anchor m z.2) z.1
  have hw : prob P (fun z => W z.1) ≤ ε/2 := by
    rw [train_prob]
    exact @h₁ inst
  have he : P.expect F ≤ δ*(ε/2) := by
    unfold P
    rw [splitLaw,expect_bind]
    exact ((M.joint (E.front m) E.u).expect_mono
      (fun z => M.soft_error E a i hB.le hf m z)).trans
        (((M.joint (E.front m) E.u).expect_const _).le.trans h₄.le)
  have h : δ*(prob P A - prob P (fun z => W z.1)) ≤ P.expect F := by
    apply validate_bound P hδ (fun _ => abs_nonneg _)
    intro z hz hh
    refine ⟨hz.1,fun hsep => ?_⟩
    have hp : E.amplitude b ≤ R z.1 + 4*E.u^2*b^2/E.front m :=
      M.soft_amplitude (E := E) hu h₂.2 (E.anchor m z.1.2) z.1.1 a i (hsep (a,i) hai)
    have hg : ¬ δ < T z := hz.2
    have hx : |T z - R z.1| ≤ δ := hh
    have heq : E.amplitude b = 4*δ := by unfold δ; ring
    linarith only [hp,heq,hg,h₃,abs_le.mp hx,hδ]
  change prob P A ≤ ε
  linarith only [hw,le_of_mul_le_mul_left (h.trans he) hδ]

theorem block_soft (hl : M.Classes π (M.leftLaw 1).val) (hai : π.val a ≠ π.val i)
    (hb : 1 ≤ b) (hu : ∀ c l, M.kernel c l ≤ b) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ [NeZero m],
      prob (M.joint (E.size m) 1) (fun z => E.checkBlock m z.2 ∧
        ¬ (E.amplitude b / 4) / (E.w+2) <
          correlation (M.contrast a i) (E.blockSoft m) z) ≤ ε := by
  filter_upwards [M.held_soft E π hl hai hb hu hε] with m hm
  intro inst
  have hpos := Nat.pos_of_ne_zero (NeZero.ne m)
  let A := fun z : Sample (E.front m) L × Batch L (E.front m) m =>
    E.flag m z.1.2 ∧ ¬ E.amplitude b/4 < testCorr (M.contrast a i) (E.soft m) z
  have he : prob (M.joint (E.size m) 1) (fun z => A (observeSample z)) =
      prob (M.splitLaw E.u (E.front m) m) A := by
    rw [prob,prob,splitLaw,expect_bind]
    exact M.train_holdout (E.test_rate m hpos) (fun z v => hit A (z,v))
  apply le_trans _ (he.le.trans (@hm inst))
  apply prob_mono
  intro z hz
  refine ⟨hz.1,fun h => hz.2 ?_⟩
  apply lt_of_lt_of_eq _ (full_corr (M.contrast a i) (E.soft m) z).symm
  have hm' : (m:ℝ) / ↑(E.front m + m:ℕ) = 1/((E.w:ℝ)+2) := by
    change (m:ℝ)/E.size m = _
    rw [E.size_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  rw [hm',one_div,← div_eq_inv_mul]
  exact div_lt_div_of_pos_right h (by positivity)

end SBM
end Visibility
