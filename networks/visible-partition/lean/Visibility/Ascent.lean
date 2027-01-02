module

public import Visibility.Correction

@[expose] public section
noncomputable section
namespace Visibility.SBM
open Astra MeasureTheory Filter Topology

variable {L : Type*} [Fintype L] (S : SBM L) {k : ℕ}
  {μ ν : Law L} {t : ℝ}

theorem mixed_diff (t : ℝ) {m p : Fin k → Law L} {a b : Law L} (hm : ∀ i, Astra.Refines (m i) (p i))
    (ha : Astra.Refines a b) :
    S.testedMean t m b - S.testedMean t m a ≤ S.testedMean t p b - S.testedMean t p a := by
  have he (z : Children L k) :
      S.test t (fun u => S.probe b u - S.probe a u) z =
        S.test t (S.probe b) z - S.test t (S.probe a) z := by
    simp only [test,mul_sub]
  have h := S.test_order hm t (S.probe_diff_supported ha)
  simp only [he, integral_sub (compact_int (S.test_cont t (S.probe_cont b)))
    (compact_int (S.test_cont t (S.probe_cont a)))] at h
  exact h

theorem mixed_step (t : ℝ) (hm : S.HasPrior μ) (hn : S.HasPrior ν) (ho : Astra.Refines μ ν ∨ Astra.Refines ν μ)
    {s : Finset (Fin (k+1))} {i : Fin (k+1)} (hi : i ∉ s) :
    S.marginalSite t μ ν k - S.marginalSite t μ μ k ≤
      S.mixedSite t (mixChild (fun _ => μ) (fun _ => ν) (insert i s)) -
      S.mixedSite t (mixChild (fun _ => μ) (fun _ => ν) s) := by
  let M := mixChild (fun _ : Fin (k+1) => μ) (fun _ => ν)
  have hr : M (insert i s) ∘ i.succAbove = M s ∘ i.succAbove := child_rest _ _ _ _
  have hj : M (insert i s) i = ν := by simp [M,mixChild]
  have hj' : M s i = μ := by simp [M,mixChild,hi]
  have hc : S.HasPrior (M (insert i s) i) := hj.symm ▸ hn
  have hc' : S.HasPrior (M s i) := hj'.symm ▸ hm
  change _ ≤ S.mixedSite t (M (insert i s)) - S.mixedSite t (M s)
  rw [S.mixed_insert t _ i hc,S.mixed_insert t _ i hc',hr,hj,hj',add_sub_add_left_eq_sub]
  rcases ho with h | h
  · apply S.mixed_diff t _ h
    intro j
    simp only [M,Function.comp_apply,mixChild]
    split
    · exact h
    · exact Astra.Refines.refl _
  · have hr' (j) : Astra.Refines ((M s ∘ i.succAbove) j) μ := by
      simp only [M,Function.comp_apply,mixChild]
      split
      · exact h
      · exact Astra.Refines.refl _
    have he := S.mixed_diff t (p := fun _ => μ) hr' h
    unfold marginalSite
    linarith

theorem site_support (t : ℝ) (hm : S.HasPrior μ) (hn : S.HasPrior ν) (ho : Astra.Refines μ ν ∨ Astra.Refines ν μ)
    (k : ℕ) :
    ((k+1 : ℕ) : ℝ) * (S.marginalSite t μ ν k - S.marginalSite t μ μ k) ≤
      S.site t ν (k+1) - S.site t μ (k+1) := by
  let m := mixChild (fun _ : Fin (k+1) => μ) (fun _ => ν)
  have h (s : Finset (Fin (k+1))) :
      (s.card : ℝ) * (S.marginalSite t μ ν k - S.marginalSite t μ μ k) ≤
        S.mixedSite t (m s) - S.site t μ (k+1) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show m ∅ = fun _ => μ by funext; simp [m,mixChild]]
      have he : S.mixedSite t (fun _ : Fin (k+1) => μ) = S.site t μ (k+1) := rfl
      simp [he]
    | @insert i s hi ih =>
      have he := S.mixed_step t hm hn ho hi
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      unfold m at *
      linarith
  have he := h Finset.univ
  rw [show m Finset.univ = fun _ => ν by funext; simp [m,mixChild],
    Finset.card_univ,Fintype.card_fin] at he
  exact he

theorem psi_support (ht : 0 ≤ t) (hm : S.HasPrior μ) (hn : S.HasPrior ν)
    (ho : Astra.Refines μ ν ∨ Astra.Refines ν μ) :
    t * (S.coupling (S.updateLaw ht hm) ν - S.coupling (S.updateLaw ht hm) μ) ≤ S.psi t ν - S.psi t μ := by
  have hl := ((S.marginal_sum ht hm ν).sub (S.marginal_sum ht hm μ)).mul_left t
  have hr := (hasSum_nat_add_iff' 1).mpr ((S.site_sum ht ν).sub (S.site_sum ht μ))
  simp only [Finset.sum_range_one,S.site_zero t ν μ,sub_self,sub_zero] at hr
  rw [← hl.tsum_eq,← hr.tsum_eq]
  apply Summable.tsum_le_tsum _ hl.summable hr.summable
  intro k
  have he : pois t (k+1) * ((k+1 : ℕ) : ℝ) = t * pois t k := by
    unfold pois
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
    have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have h := mul_le_mul_of_nonneg_left (S.site_support t hm hn ho k) (pois_nonneg ht (k+1))
  rw [← mul_assoc,he] at h
  linarith

theorem ascent (ht : 0 ≤ t) (hm : S.HasPrior μ)
    (ho : Astra.Refines μ (S.updateLaw ht hm) ∨ Astra.Refines (S.updateLaw ht hm) μ) :
    S.potential t μ ≤ S.potential t (S.updateLaw ht hm) := by
  have h := S.psi_support ht hm (S.bp_prior ht hm) ho
  rw [S.coupling_comm _ μ] at h
  have he := mul_le_mul_of_nonneg_left (S.ordered_square ho) ht
  simp only [potential,H_coupling]
  linarith

theorem orbit_fixed (ht : 0 ≤ t) (x : S.Domain)
    (ho : Astra.Refines x.val (S.iterateBP ht x).val ∨ Astra.Refines (S.iterateBP ht x).val x.val) :
    ∃ ν : Law L, S.Fixed t ν ∧ S.potential t x.val ≤ S.potential t ν := by
  let T := S.iterateBP ht
  let a := fun n : ℕ => T^[n] x
  have hs (n : ℕ) : a (n+1) = T (a n) := Function.iterate_succ_apply' _ _ _
  have hmono {u v : S.Domain} (h : Astra.Refines u.val v.val) :
      Astra.Refines (T u).val (T v).val := S.bp_mono ht u.property v.property h
  have hdir : (∀ n, Astra.Refines (a n).val (a (n+1)).val) ∨
      (∀ n, Astra.Refines (a (n+1)).val (a n).val) := by
    rcases ho with h|h
    · left
      intro n
      induction n with
      | zero => exact h
      | succ n ih => rw [hs (n+1), hs n]; rw [hs n] at ih; exact hmono ih
    · right
      intro n
      induction n with
      | zero => exact h
      | succ n ih => rw [hs (n+1), hs n]; rw [hs n] at ih; exact hmono ih
  have he (n : ℕ) : S.potential t (a n).val ≤ S.potential t (a (n+1)).val := by
    have hc : Astra.Refines (a n).val (a (n+1)).val ∨ Astra.Refines (a (n+1)).val (a n).val :=
      hdir.imp (fun h => h n) (fun h => h n)
    rw [hs] at hc ⊢
    exact S.ascent ht (a n).property hc
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let y := (U.map a).lim
  have hy : Tendsto a (U : Filter ℕ) (𝓝 y) := (U.map a).le_nhds_lim
  have hy' : Tendsto (fun n => a (n+1)) (U : Filter ℕ) (𝓝 (T y)) := by
    simp only [hs]
    exact (S.bp_continuous ht).continuousAt.tendsto.comp hy
  have eq (f : Msg L → ℝ) (hf : Supported f) :
      ∫ v, f v ∂y.val.toMeasure = ∫ v, f v ∂(T y).val.toMeasure := by
    let g := fun m : S.Domain => ∫ v, f v ∂m.val.toMeasure
    have hg : Continuous g := (law_cont hf.1).comp continuous_subtype_val
    apply mono_obs_limit (f := g ∘ a) (Ultrafilter.of_le atTop)
      (hg.continuousAt.tendsto.comp hy) (hg.continuousAt.tendsto.comp hy')
    exact hdir.imp (fun h n => h n f hf) (fun h n => h n f hf)
  have hfix : T y = y := Subtype.ext (Astra.Refines.antisymm
    (fun f hf => (eq f hf).ge) (fun f hf => (eq f hf).le))
  refine ⟨y.val,(S.iter_eq_iff ht _).mp hfix,?_⟩
  have hlim := (S.potential_cont ht).continuousAt.tendsto.comp (continuous_subtype_val.tendsto _ |>.comp hy)
  exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
    monotone_nat_of_le_succ he (Nat.zero_le n))

theorem ordered_bound (ht : 0 ≤ t) (hm : S.HasPrior μ)
    (ho : Astra.Refines μ (S.updateLaw ht hm) ∨ Astra.Refines (S.updateLaw ht hm) μ) :
    S.potential t μ ≤ S.F t := by
  obtain ⟨ν,hf,he⟩ := S.orbit_fixed ht ⟨μ,hm⟩ ho
  exact he.trans (S.fixed_le ht hf)

end Visibility.SBM
