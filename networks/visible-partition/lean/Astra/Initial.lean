module

public import Astra.StartValue
public import Astra.ZeroDensity

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Supply Binary
variable {L Y Z : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype Y] [Fintype Z]
    (S : Sym L) {n : ℕ} [NeZero n] {A : Supply L} {B : Signal (Labels n L) Y}

namespace Sym
omit [NeZero n] in
theorem enrich_zero (B : Signal (Labels n L) Y) :
    S.enrich B 0 = B.cost (S.model.iid n) / n := by
  simp only [enrich,after,Model.graphD,zero_div,divergence_zero,expect_const,add_zero]

omit [NeZero n] in
theorem enrich_cont_zero (B : Signal (Labels n L) Y) :
    ContinuousWithinAt (S.enrich B) (Set.Ici 0) 0 := by
  unfold enrich after expect
  apply continuousWithinAt_const.add
  apply tendsto_finsetSum
  intro y _
  apply continuousWithinAt_const.mul
  have he : ContinuousWithinAt (fun t : ℝ => t/n) (Set.Ici 0) 0 :=
    continuousWithinAt_id.div_const _
  apply ContinuousWithinAt.div_const
  have hi := divergence_cont ((S.model.iid n).posterior B.send y) (S.model.weights n)
    S.upper_ge (S.bounded n)
  have hz : ContinuousWithinAt (divergence ((S.model.iid n).posterior B.send y)
    (S.model.weights n)) (Set.Ici 0) ((fun t : ℝ => t/n) 0) := by simpa using hi
  have hm : Set.MapsTo (fun x : ℝ => x/n) (Set.Ici 0) (Set.Ici 0) :=
    fun x hx => div_nonneg hx (Nat.cast_nonneg _)
  exact hz.comp (f := fun x : ℝ => x/n) he hm

theorem enrich_cont {T : ℝ} (hT : S.regular n T) (B : Signal (Labels n L) Y) :
    ContinuousOn (S.enrich B) (Set.Icc 0 T) := by
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    exact (S.enrich_cont_zero B).mono Set.Icc_subset_Ici_self
  · exact (S.enrich_deriv B (S.small h (S.regular_down hT ht.2))).continuousAt.continuousWithinAt

end Sym

/-- The induction invariant for finite sequences of (possibly distinct) side marks. -/
structure Matches (A : Supply L) (B : Signal (Labels n L) Y) : Prop where
  stable : B.Stable (n*A.mass*(2*S.width)^2) (A.mass*(2*S.width))
  site : ∃ f : C(Msg L,ℝ), Prices B f ∧ S.RegularTest f ∧ S.InitialApprox f n A

namespace Matches
variable {S}

omit [DecidableEq L] [NeZero n] in
theorem empty : Matches S blank (Signal.empty (Labels n L)) := by
  constructor
  · simpa only [blank,mul_zero,zero_mul] using
      (Signal.stable_empty (n := n) (L := L))
  · refine ⟨0,?_,S.regular_zero,S.initial_empty n⟩
    intro p
    rw [Signal.cost_eq]
    simp [Signal.empty,Signal.mix,Λ_one]

theorem add (h : Matches S A B) (D : Direction L Z) :
    Matches S (A.push (unitRate_pos n).le ⟨D.law,D.law_centered⟩) (B.both (D.mark S n)) := by
  constructor
  · have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hc := B.stable_both _ h.stable (D.mark_stable S)
    rw [push_mass]
    convert hc using 1 <;> unfold unitRate <;> field_simp
  · obtain ⟨f,hp,hf,ha⟩ := h.site
    exact ⟨S.charge D f n,hp.add S D,S.charge_reg D f hf,S.initial_add D f hf ha⟩

theorem initial (h : Matches S A B) {M : ℝ} (ha : Fits M 0 A) :
    |S.enrich B 0 - S.enrichedF ha| ≤ A.mass*unitRate n*S.markBound := by
  obtain ⟨f,hp,_,he⟩ := h.site
  have hf : B.cost (S.model.iid n) / n = f (origin L) := by
    have hi : S.model.prior.message = origin L := rfl
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [Model.iid,hp]
    simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn]
  have hb : Fits M 0 (blank (L := L)) := ⟨ha.pos,le_rfl,by simpa [blank] using ha.pos.le⟩
  have hh := he blank A M hb ha (by simp [blank]) (fun _ _ => by simp [moment,blank])
  rw [S.start_blank] at hh
  rwa [S.enrich_zero,hf,S.zero_value ha blank.law]

end Matches
end Astra
