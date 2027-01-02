module
public import Visibility.SoftBlock
public import Visibility.SoftPrefix

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net.Experiment
variable {L : Type*} (E : Experiment)

open scoped Classical in
def guarded (j : ℕ) (f : L → ℝ) (n : ℕ) (z : Sample n L) :=
  if E.claim = j ∧ E.test n z.2 then correlation f (E.score n) z else 1

end Net.Experiment

namespace SBM
open Net
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq L]
    (M : SBM L) (E : Experiment) {a i : L}

theorem trial_soft (π : Grouping L (Fin E.claim))
    (hl : M.Classes π (M.leftLaw 1).val) (hai : π.val a ≠ π.val i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      prob (M.joint n 1) (fun z =>
        E.test n z.2 ∧ ¬ δ < correlation (M.contrast a i) (E.score n) z) ≤ ε := by
  obtain ⟨_,b,_,hb,hu⟩ := M.two_sided_bound
  let r := E.amplitude b/4/(E.w+2)
  have hr : 0 < r := by have := E.amplitude_pos b; unfold r; positivity
  refine ⟨r/2,half_pos hr,fun ε hε => ?_⟩
  have hd : 0 < ε^2/E.factor b := div_pos (by positivity) (E.factor_pos b)
  have h := M.block_soft E π hl hai hb (fun c l => (hu c l).2) hd
  filter_upwards [E.large (b := b),E.batch_large.eventually h] with n hn he
  have : NeZero (E.batch n) := ⟨hn.1.ne'⟩
  let A := fun z : Sample (E.size (E.batch n)) L => E.checkBlock (E.batch n) z.2 ∧
      ¬ r < correlation (M.contrast a i) (E.blockSoft (E.batch n)) z
  have hx := M.prefix_control (E.fits n) _ (E.slack n) hn.2.1
    (fun c l => (hu c l).2) hn.2.2 A
  have hs : prob (M.joint n 1) (fun z => A (prefixSample (E.fits n) z)) ≤ ε :=
    le_of_sq_le_sq (hx.trans
      ((mul_le_mul_of_nonneg_left (@he inferInstance) (E.factor_pos b).le).trans_eq
        (mul_div_cancel₀ _ (E.factor_pos b).ne'))) hε.le
  apply le_trans _ hs
  apply prob_mono
  intro z hz
  exact ⟨(E.test_eq hn.1 _).mp hz.1,fun h => hz.2 (E.score_corr hn.1 _ z r hr h)⟩

theorem guarded_away (π : Grouping L C)
    (hl : M.Classes π (M.leftLaw 1).val) (hai : π.val a ≠ π.val i) :
    Away (fun n => M.joint n 1) (E.guarded (Fintype.card C) (M.contrast a i)) := by
  classical
  by_cases he : E.claim = Fintype.card C
  · let e := Fintype.equivFinOfCardEq (α := C) he.symm
    let ρ : Grouping L (Fin E.claim) := ⟨e ∘ π.val,e.surjective.comp π.property⟩
    have hρ : M.Classes ρ (M.leftLaw 1).val := fun a b => e.injective.eq_iff.trans (hl a b)
    obtain ⟨δ,hδ,h⟩ := M.trial_soft E ρ hρ (e.injective.ne hai)
    refine ⟨min δ (1/2),lt_min hδ (by norm_num),?_⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h _ (half_pos hε)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (prob_nonneg _ _)]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply le_trans _ hn
    apply prob_mono
    intro z hz
    by_cases hp : E.test n z.2
    · rw [Experiment.guarded,ite_eq_left (And.intro he hp)] at hz
      exact ⟨hp,fun h' => hz ((min_le_left _ _).trans_lt h')⟩
    · have hlt : min δ (1/2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
      exact (hz (by simpa [Experiment.guarded,hp] using hlt)).elim
  · refine ⟨1/2,by norm_num,?_⟩
    unfold Vanishes prob hit
    norm_num [Experiment.guarded,he]

end SBM
end Visibility
