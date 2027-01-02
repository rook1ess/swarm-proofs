module

public import Astra.BlockTest

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory
variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L) {μ ν : Law L}

omit [Nontrivial L] in
theorem pair_diff (ν μ : Law L) :
    gapEval ν μ (fun x => S.probe ν x - S.probe μ x) = S.pairRemainder ν μ := by
  rw [gapEval,integral_sub (compact_int (S.probe_cont ν)) (compact_int (S.probe_cont μ)),
    integral_sub (compact_int (S.probe_cont ν)) (compact_int (S.probe_cont μ))]
  rfl

theorem ordered_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν : Law L, Refines μ ν →
      (gapEval ν μ purity)^2 ≤ C*S.pairRemainder ν μ := by
  obtain ⟨T,G,hT,hG⟩ := S.axis_cover
  let R := 2*(T.card*S.blockCost+1)
  have hB := S.blockCost_pos
  have hR : 0 < R := by unfold R; positivity
  refine ⟨2*R,by positivity,?_⟩
  intro μ ν h
  let A := gapEval ν μ purity
  have ha : 0 ≤ A := purity_mono h
  choose f d hf hd hk he using fun c => S.block_test h hR (G c) (hG c)
  have hg := HasChord.sum T f d hf
  have hw (x y : Msg L) : 0 ≤ gapEval ν μ (S.rem x y) :=
    (S.rem_chord x y).mono h (S.crossRem_nonneg x y)
  have hh (x y : Msg L) : A*chordSq x y ≤
      1*(R*gapEval ν μ (S.rem x y) + A*(∑ c ∈ T, d c x y)) := by
    rw [one_mul]
    by_cases hl : S.light ν μ R x y
    · have hz := (mul_nonneg hR.le (hw x y)).trans_lt hl
      have hu : 0 < chordSq x y := pos_of_mul_pos_right hz ha
      obtain ⟨c,hc,hg⟩ := hT (x,along x y hu)
      exact (mul_le_mul_of_nonneg_left ((he c x y hu hg hl).trans
        (Finset.single_le_sum (f := fun i => d i x y) (fun i _ => hd i x y) hc)) ha).trans
        (le_add_of_nonneg_left (mul_nonneg hR.le (hw x y)))
    exact (le_of_not_gt hl).trans (le_add_of_nonneg_right
      (mul_nonneg ha (Finset.sum_nonneg fun c _ => hd c x y)))
  have ht := purity_chord.compare ((S.diff_chord μ ν).combo hg R A) h A 1 hh
  rw [one_mul,linear_gap _ _ _ _ (S.diff_chord μ ν).cont hg.cont,
    S.pair_diff,(linear_gap _ _).sum T f (fun i => (hf i).cont)] at ht
  have hi : R*(∑ c ∈ T, gapEval ν μ (f c)) ≤ T.card*(S.blockCost*A) := by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,nsmul_eq_mul] using!
      Finset.sum_le_sum (s := T) (fun c _ => hk c)
  have hj : 2*(∑ c ∈ T, gapEval ν μ (f c)) ≤ A := by
    apply le_of_mul_le_mul_left _ hR
    apply le_trans (b := 2*(T.card*(S.blockCost*A)))
    · linarith only [hi]
    · unfold R; linarith only [ha]
  change A^2 ≤ _
  change A*A ≤ R*S.pairRemainder ν μ + A*(∑ c ∈ T, gapEval ν μ (f c)) at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hj ha]

end Astra.Sym
