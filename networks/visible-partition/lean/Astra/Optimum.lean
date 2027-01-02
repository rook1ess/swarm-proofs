module

public import Astra.FarEnd

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {L : Type*} [Fintype L]

theorem invariant_closed : IsClosed {x : Balanced L | Invariant x.val} := by
  unfold Invariant
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro σ
  apply isClosed_iInter
  intro f
  apply isClosed_iInter
  intro hf
  exact isClosed_eq ((law_cont (hf.comp (relabel_cont σ))).comp continuous_subtype_val)
    ((law_cont hf).comp continuous_subtype_val)

namespace Sym
open Chain
variable [DecidableEq L] [Nontrivial L] (S : Sym L) {t : ℝ}

/-- At every nonnegative density, permutation-invariant laws attain the unrestricted
    optimum. The argument stays entirely in the message space. -/
theorem symmetric_optimum (ht : 0 ≤ t) : S.SymmetricOptimum t := by
  let B := {u : Balanced L | S.iterateBP ht u = u ∧ Invariant u.val}
  have hc : IsCompact B := (S.fixed_compact ht).inter_right invariant_closed
  have hn : B.Nonempty :=
    ⟨⟨trivialLaw L,trivial_centered⟩,(S.iter_eq_iff ht _).mpr (S.fixed_trivial ht),invariant_origin⟩
  obtain ⟨u,hu,hm⟩ := hc.exists_isMaxOn hn (S.Φ_continuous ht).continuousOn
  have hf := (S.iter_eq_iff ht u).mp hu.1
  refine ⟨u.val,hu.2,hf,le_antisymm (S.fixed_le ht hf) (sub_nonpos.mp ?_)⟩
  obtain ⟨μ,hμ,he⟩ := S.attained ht
  rw [← he]
  refine vanish_size (B := t/2 * cc S (full L) (full L)) ?_
  intro w
  obtain ⟨v,hi,hv,hcmp⟩ := symmetric_lower S ht w (b := ⟨μ,hμ.1⟩) hμ
  have huv : S.Φ t v.val ≤ S.Φ t u.val := hm ⟨(S.iter_eq_iff ht _).mpr hv,hi⟩
  rw [← mul_div_assoc] at hcmp
  rw [mul_comm,← le_div_iff₀ (size_pos w)]
  exact (sub_le_sub_left huv _).trans hcmp

end Sym
end Astra
