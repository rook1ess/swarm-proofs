module

public import Astra.AnalyticMean

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Direction Binary Supply Chain

variable {L Y : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype Y]
  {S : Sym L} {n : ℕ} [NeZero n] {A : Supply L} {B : Signal (Labels n L) Y}

theorem Matches.padded (h : Matches S A B) (j : ℕ) :
    Matches S (A.noise n j) (S.padded B j) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hs (j : ℕ) : (S.padded B j).Stable (n*(A.noise n j).mass*(2*S.width)^2)
      ((A.noise n j).mass*(2*S.width)) := by
    have hh := S.pad_stable B h.stable (le_refl j)
    rw [noise_mass]
    convert hh using 1 <;> unfold unitRate <;> field_simp
  induction j with
  | zero =>
    refine ⟨hs _,?_⟩
    obtain ⟨f,hp,hf,hi⟩ := h.site
    refine ⟨f,?_,hf,?_⟩
    · intro p
      rw [Sym.padded,Signal.cost_both,hp]
      simp only [Signal.copies_zero,after,expect_const,add_zero]
    intro R Q M hR hQ he hm
    rw [noise_mass,Nat.cast_zero,zero_mul,add_zero] at he ⊢
    exact hi _ _ _ hR hQ he (by
      intro g hg
      simpa only [noise_moment _ _ _ hg,Nat.cast_zero,zero_mul,add_zero] using hm g hg)
  | succ j ih =>
    obtain ⟨f,hp,hf,hi⟩ := (ih.add (noisyLabel L)).site
    have he : (⟨(noisyLabel L).law,(noisyLabel L).law_centered⟩ : Balanced L) = full L :=
      Subtype.ext noisyLabel_law
    rw [he] at hi
    refine ⟨hs _,f,?_,hf,?_⟩
    · intro p
      rw [← hp]
      unfold Sym.padded
      rw [Signal.future_cost]
      rw [Signal.cost_both (B.both _)]
      rfl
    intro R Q M hR hQ he hm
    rw [noise_succ_mass] at he ⊢
    apply hi R Q M hR hQ he
    intro g hg
    rw [push_int _ _ _ hg]
    simpa only [noise_succ_moment _ _ _ hg] using hm g hg

theorem Matches.zero_diff (h : Matches S A B) (j : ℕ) :
    |S.enrich (S.padded B j) 0 - S.analytic n A 0 j| ≤
      (A.mass+j*unitRate n)*unitRate n*S.markBound := by
  rw [Sym.analytic,S.free_eq (standard _ le_rfl)]
  exact (h.padded j).initial _

namespace Sym
variable (S) (B) {t : ℝ}

theorem scaled_start (ht : 0 ≤ t) (hn : S.regular n t) :
    S.enrich (S.padded B 0) t = S.enrich B t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [enrich_zero,enrich_zero,padded,Signal.cost_both]
    simp [Signal.copies_zero,after]
  exact S.pad_start B (S.small h hn)

theorem scaled_steps (ht : 0 ≤ t) (hn : S.regular n t) :
    BoundedSteps (S.scaled B t) S.markBound := by
  rcases ht.eq_or_lt with h|h
  · subst t
    let p := S.model.iid n
    let R := Direction.noisy S n
    have hz (j) : S.scaled B 0 j = (B.both (R.copies j)).cost p := by
      rw [scaled,enrich_zero,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]; rfl
    have he (j) : S.scaled B 0 (j+1) - S.scaled B 0 j = B.future p R j := by
      rw [hz,hz,Signal.future_cost,add_sub_cancel_left]
    exact ⟨⟨by simp only [he]; exact B.future_inc p R,fun _ => rfl⟩,
      fun j => by rw [he]; exact B.future_bound p R S.upper_ge (S.noisy_bound (n := n)) j⟩
  let s := S.small h hn
  have he := S.steps B s
  have hh (j) : S.scaled B t (j+1) - S.scaled B t j = S.noiseSlope B s j := he.2 j
  exact ⟨⟨by simp only [hh]; exact he.1, fun _ => rfl⟩,
    fun j => by rw [hh]; exact S.noise_bounds B s j⟩

theorem graph_dir (s : Small (t/n) S.upper) {Z : Type*} [Fintype Z] (D : Direction L Z) (j : ℕ) :
    n*(S.enrich (S.padded (B.both (D.mark S n)) j) t - S.enrich (S.padded B j) t) =
      S.coupling (S.windowLaw B s j) D.law := by
  have he : S.enrich (S.padded (B.both (D.mark S n)) j) t =
      S.enrich ((S.padded B j).both (D.mark S n)) t := by
    rw [S.enrich_cost _ s,S.enrich_cost _ s]
    unfold data padded
    rw [Signal.cost_both _ (S.graphSignal s),Signal.cost_both _ (S.graphSignal s),
      Signal.cost_swap B (D.mark S n),Signal.after_swap B (D.mark S n)]
  rw [he,S.graph_mark _ s,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]
  rfl

end Sym
end Astra
