module

public import Astra.Ascent

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter Topology

theorem mono_obs_limit {f : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {a b : ℝ} (ha : Tendsto f l (𝓝 a)) (hb : Tendsto (fun n => f (n+1)) l (𝓝 b))
    (hm : (∀ n, f n ≤ f (n+1)) ∨ (∀ n, f (n+1) ≤ f n)) : a = b := by
  rcases hm with hm | hm
  · have h := monotone_nat_of_le_succ hm
    apply le_antisymm (le_of_tendsto_of_tendsto ha hb (Eventually.of_forall hm))
    apply le_of_tendsto hb
    apply Eventually.of_forall
    intro n
    apply ge_of_tendsto ha
    exact (eventually_ge_atTop (n+1)).filter_mono hl |>.mono fun m hmn => h hmn
  · have h := antitone_nat_of_succ_le hm
    refine le_antisymm ?_ (le_of_tendsto_of_tendsto hb ha (Eventually.of_forall hm))
    apply ge_of_tendsto hb
    apply Eventually.of_forall
    intro n
    apply le_of_tendsto ha
    exact (eventually_ge_atTop (n+1)).filter_mono hl |>.mono fun m hmn => h hmn

namespace Sym
variable {L : Type*} [Fintype L] [Nonempty L] (S : Sym L) {t u : ℝ}
  {μ ν : Law L}

theorem orbit_fixed (ht : 0 ≤ t) (x : Balanced L)
    (ho : Refines x.val (S.iterateBP ht x).val ∨ Refines (S.iterateBP ht x).val x.val) :
    ∃ ν : Law L, S.Fixed t ν ∧ S.Φ t x.val ≤ S.Φ t ν := by
  let T := S.iterateBP ht
  let a := fun n : ℕ => T^[n] x
  have hs (n : ℕ) : a (n+1) = T (a n) := Function.iterate_succ_apply' _ _ _
  have hmono {u v : Balanced L} (h : Refines u.val v.val) :
      Refines (T u).val (T v).val := S.bp_mono ht u.property v.property h
  have hdir : (∀ n, Refines (a n).val (a (n+1)).val) ∨
      (∀ n, Refines (a (n+1)).val (a n).val) := by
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
  have he (n : ℕ) : S.Φ t (a n).val ≤ S.Φ t (a (n+1)).val := by
    have hc : Refines (a n).val (a (n+1)).val ∨ Refines (a (n+1)).val (a n).val :=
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
    let g := fun m : Balanced L => ∫ v, f v ∂m.val.toMeasure
    have hg : Continuous g := (law_cont hf.1).comp continuous_subtype_val
    apply mono_obs_limit (f := g ∘ a) (Ultrafilter.of_le atTop)
      (hg.continuousAt.tendsto.comp hy) (hg.continuousAt.tendsto.comp hy')
    exact hdir.imp (fun h n => h n f hf) (fun h n => h n f hf)
  have hfix : T y = y := Subtype.ext (Refines.antisymm
    (fun f hf => (eq f hf).ge) (fun f hf => (eq f hf).le))
  refine ⟨y.val,(S.iter_eq_iff ht _).mp hfix,?_⟩
  have hlim := (S.Φ_continuous ht).continuousAt.tendsto.comp hy
  exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
    monotone_nat_of_le_succ he (Nat.zero_le n))

theorem ordered_bound (ht : 0 ≤ t) (hm : Centered μ)
    (ho : Refines μ (S.bpLaw ht hm) ∨ Refines (S.bpLaw ht hm) μ) :
    S.Φ t μ ≤ S.F t := by
  obtain ⟨ν,hf,he⟩ := S.orbit_fixed ht ⟨μ,hm⟩ ho
  exact he.trans (S.fixed_le ht hf)

theorem from_fixed (ht : 0 ≤ t) (hu : 0 ≤ u) (hf : S.Fixed u μ) :
    S.Φ t μ ≤ S.F t := by
  have he : S.bpLaw hu hf.1 = μ := ProbabilityMeasure.toMeasure_injective hf.2
  apply S.ordered_bound ht hf.1
  rcases le_total u t with h | h
  · left
    have hr := S.density_mono hf.1 hu ht h
    rw [he] at hr
    exact hr
  · right
    have hr := S.density_mono hf.1 ht hu h
    rw [he] at hr
    exact hr

variable [Nontrivial L]

theorem F_support (ht : 0 ≤ t) (hu : 0 ≤ u) (hf : S.Fixed u μ) :
    S.Φ u μ + (t-u)*(S.coupling μ μ/2) ≤ S.F t :=
  (S.fixed_support ht hu hf).trans (S.from_fixed ht hu hf)

theorem F_mono (hu : 0 ≤ u) (hut : u ≤ t) : S.F u ≤ S.F t := by
  obtain ⟨μ,hf,he⟩ := S.attained hu
  have h := S.F_support (hu.trans hut) hu hf
  rw [he] at h
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hut) (div_nonneg (S.coupling_nonneg μ μ) (by norm_num)))) h

theorem F_growth (hu : 0 ≤ u) (hf : S.Fixed u μ) (hm : μ ≠ trivialLaw L)
    (he : S.Φ u μ = S.F u) :
    ∃ c, 0 < c ∧ RightGrowth S.F u c := by
  refine ⟨S.coupling μ μ/2, half_pos (S.coupling_pos hm),fun t ht => ?_⟩
  have h := S.F_support (hu.trans ht.1) hu hf
  linarith

end Sym
end Astra
