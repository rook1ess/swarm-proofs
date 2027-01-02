module

public import Astra.MarkedState

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Binary

variable {L Y : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype Y]
  (S : Sym L) {n : ℕ} [NeZero n] (B : Signal (Labels n L) Y) {t : ℝ}

theorem gradient_bound (s : Small (t/n) S.upper) (p : FiniteLaw (Labels n L)) :
    |S.model.graphSlope p t| ≤ 2*S.markBound := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Model.graphSlope,abs_div,abs_of_pos (pow_pos hn _),div_le_iff₀ (pow_pos hn _)]
  let w := S.model.weights n
  have he (g : Graph n) (i : Edge n) : |edgeRate p w (t/n) g i| ≤ 2*S.markBound := by
    cases hg : g i
    · have hc : predict p w (t/n) g i ∈ Set.Ioc 0 (2*S.upper) :=
        mean_odds _ _ s (fun x => S.bounded n x i)
      have hl := sub_pos.mpr s.domain.2
      simp only [edgeRate,hg,Bool.false_eq_true,↓reduceIte,abs_div,abs_of_pos hl,
        abs_of_nonneg (Λ_nonneg hc.1),div_le_iff₀ hl]
      exact (Λ_cap s.top hc).trans (show S.markBound ≤ _ by
        nlinarith [mul_le_mul_of_nonneg_right s.half S.markBound_pos.le])
    · simp only [edgeRate,hg,↓reduceIte,abs_zero]
      exact mul_nonneg (by norm_num) S.markBound_pos.le
  apply abs_expect_le
  intro g
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he g i)).trans
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_comm (2*S.markBound)]
  exact mul_le_mul_of_nonneg_right (edge_count _) (mul_nonneg (by norm_num) S.markBound_pos.le)

theorem growth (ht : 0 ≤ t) (hreg : S.regular n t) :
    |S.enrich B t - S.enrich B 0| ≤ t*(2*S.markBound) := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope _ _ h
    (S.enrich_cont hreg B) (fun x hx => S.enrich_deriv B
      (S.small hx.1 (S.regular_down hreg hx.2.le)))
  rw [sub_zero,eq_div_iff h.ne'] at he
  rw [← he,abs_mul,abs_of_pos h,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ ht
  exact abs_expect_le _ fun _ => S.gradient_bound (S.small hu.1 (S.regular_down hreg hu.2.le)) _

end Astra.Sym
