module

public import Astra.Seed

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory Filter Topology
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
  {t s z : ℝ} {x : Balanced L}

theorem noisy_limit (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hi : Invariant x.val) (ho : Refines x.val (S.noisy ht hz x).val) :
    ∃ y, S.noisy ht hz y = y ∧ Invariant y.val ∧
      S.scoreSeed t z x ≤ S.scoreSeed t z y := by
  let T := S.noisy ht hz
  let a := fun n : ℕ => T^[n] x
  have hs (n : ℕ) : a (n+1) = T (a n) := Function.iterate_succ_apply' _ _ _
  have hdir (n : ℕ) : Refines (a n).val (a (n+1)).val := by
    induction n with
    | zero => exact ho
    | succ n ih =>
      rw [hs (n+1),hs n]
      rw [hs n] at ih
      exact S.noisy_inc ht hz ih
  have hinv (n : ℕ) : Invariant (a n).val := by
    induction n with
    | zero => exact hi
    | succ n ih => rw [hs]; exact S.noisy_invariant ht hz _ ih
  have he (n : ℕ) : S.scoreSeed t z (a n) ≤ S.scoreSeed t z (a (n+1)) := by
    have h := hdir n
    rw [hs] at h ⊢
    exact S.noisy_ascent ht hz _ h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let y := (U.map a).lim
  have hy : Tendsto a (U : Filter ℕ) (𝓝 y) := (U.map a).le_nhds_lim
  have hy' : Tendsto (fun n => a (n+1)) (U : Filter ℕ) (𝓝 (T y)) := by
    simp only [hs]
    exact (S.noisy_cont ht hz).continuousAt.tendsto.comp hy
  have eq (f : Msg L → ℝ) (hf : Supported f) :
      ∫ v, f v ∂y.val.toMeasure = ∫ v, f v ∂(T y).val.toMeasure := by
    let g := fun m : Balanced L => ∫ v, f v ∂m.val.toMeasure
    have hg : Continuous g := (law_cont hf.1).comp continuous_subtype_val
    exact mono_obs_limit (f := g ∘ a) (Ultrafilter.of_le atTop)
      (hg.continuousAt.tendsto.comp hy) (hg.continuousAt.tendsto.comp hy')
      (Or.inl fun n => hdir n f hf)
  have hfix : T y = y := Subtype.ext (Refines.antisymm
    (fun f hf => (eq f hf).ge) (fun f hf => (eq f hf).le))
  refine ⟨y,hfix,invariant_limit (continuous_subtype_val.continuousAt.tendsto.comp hy) hinv,?_⟩
  have hlim := (S.scoreSeed_cont ht z).continuousAt.tendsto.comp hy
  exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
    monotone_nat_of_le_succ he (Nat.zero_le n))

theorem start_noisy (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ y, S.noisy ht hz y = y ∧ Invariant y.val ∧ 0 ≤ S.scoreSeed t z y := by
  let x : Balanced L := ⟨trivialLaw L,trivial_centered⟩
  obtain ⟨y,hy,hv,he⟩ := S.noisy_limit ht hz (x := x) invariant_origin
    (origin_le (S.noisy ht hz x).property)
  refine ⟨y,hy,hv,le_trans ?_ he⟩
  have hx : x.val = trivialLaw L := rfl
  rw [scoreSeed,hx,potential_trivial,zero_add]
  exact mul_nonneg (mul_nonneg ht hz.1) (S.coupling_nonneg _ _)

theorem budget (μ : Balanced L) :
    S.coupling μ.val (reveal L) ≤ 2*S.slopeBound := by
  have h := S.coupling_inc (refines_reveal μ.property) (reveal_centered (L := L))
  unfold slopeBound
  linarith

theorem noisy_upper (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hf : S.noisy ht hz x = x) :
    S.scoreSeed t z x ≤ S.F t + 2*t*z*S.slopeBound := by
  have hh : Refines (S.bpLaw ht x.property) x.val := by
    have h : Refines (S.bpLaw ht x.property) (S.noisy ht hz x).val :=
      seed_more hz (S.bp_centered ht x.property)
    rw [hf] at h
    exact h
  have h := S.ordered_bound ht x.property (Or.inr hh)
  unfold scoreSeed
  linarith [mul_le_mul_of_nonneg_left (S.budget x) (mul_nonneg ht hz.1)]

theorem noisy_support (hs : 0 ≤ s) (hst : s ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hf : S.noisy hs hz x = x) :
    S.scoreSeed s z x + (t-s)*(S.coupling x.val x.val/2) ≤ S.scoreSeed t z x := by
  let a := S.coupling (S.bpLaw hs x.property) x.val
  let g := fun u => S.ψ u x.val - u*a
  let v := fun u => S.coupling (S.bpLaw (t := max u 0) (le_max_right _ _) x.property) x.val - a
  have he (u : ℝ) (hu : 0 ≤ u) : v u = S.coupling (S.bpLaw hu x.property) x.val - a := by
    have h : S.bpLaw (t := max u 0) (le_max_right _ _) x.property = S.bpLaw hu x.property :=
      ProbabilityMeasure.toMeasure_injective
        (show S.BP (max u 0) x.val = S.BP u x.val by rw [max_eq_left hu])
    unfold v; rw [h]
  have hg : g s ≤ g t := by
    apply Binary.slope_mono (f := g) (df := v) hst
    · intro u hu
      have h₀ := hs.trans hu.1
      have h := (S.ψ_deriv h₀ x.property).sub ((hasDerivAt_id' u).mul_const a)
      rw [he u h₀]
      simp only [one_mul] at h
      exact h
    · intro u hu
      have h₀ := hs.trans hu.1.le
      rw [he u h₀]
      exact sub_nonneg.mpr (S.coupling_inc (S.density_mono x.property hs h₀ hu.1.le) x.property)
  have hc : S.coupling (S.noisy hs hz x).val x.val =
      (1-z)*a+z*S.coupling (reveal L) x.val := S.seed_coupling hz _ _
  rw [hf,S.coupling_comm (reveal L) x.val] at hc
  have ha : 0 ≤ a := S.coupling_nonneg _ _
  have hle : S.coupling x.val x.val ≤ a+z*S.coupling x.val (reveal L) := by
    linarith [mul_nonneg hz.1 ha]
  unfold g at hg
  unfold scoreSeed Φ
  linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hst)]

/-- Obtain a lower bound at a larger density, removing every perfect reveal.
    The construction stays entirely on the message space. -/
theorem remove_reveals (hs : 0 ≤ s) (hst : s ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x, S.noisy hs hz x = x ∧ Invariant x.val ∧
      (t-s)*(S.coupling x.val x.val/2) ≤ S.F t + 2*t*z*S.slopeBound := by
  have ht := hs.trans hst
  obtain ⟨x,hx,hi,hp⟩ := S.start_noisy hs hz
  have h := S.noisy_density hs ht hst hz x
  rw [hx] at h
  obtain ⟨y,hy,_,he⟩ := S.noisy_limit ht hz hi h
  refine ⟨x,hx,hi,?_⟩
  exact (le_add_of_nonneg_left hp).trans ((S.noisy_support hs hst hz hx).trans
    (he.trans (S.noisy_upper ht hz hy)))

end Astra.Sym
