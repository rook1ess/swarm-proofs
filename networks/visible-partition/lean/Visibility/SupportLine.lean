module
public import Visibility.PoissonBounds
public import Visibility.TwoTests

@[expose] public section
noncomputable section
namespace Visibility.SBM
open Astra MeasureTheory Filter Topology
variable {L : Type*} [Fintype L] (S : SBM L) {t u : ℝ} {μ : Law L}

theorem fixed_support {d : ℝ} (ht : 0 < t) (hd : 0 < d) (hf : S.Fixed d μ) :
    S.potential d μ + (t-d)*(S.coupling μ μ/2) ≤ S.potential t μ := by
  let a := S.coupling μ μ
  let g := fun s => S.psi s μ - s*a
  let v := fun s => S.coupling (S.updateLaw (t := max s 0) (le_max_right _ _) hf.1) μ - a
  have hder (s : ℝ) (hs : 0 < s) : HasDerivAt g (v s) s := by
    have h := (S.psi_deriv hs hf.1).sub ((hasDerivAt_id' s).mul_const a)
    have he : S.updateLaw (t := max s 0) (le_max_right _ _) hf.1 = S.updateLaw hs.le hf.1 := by
      apply ProbabilityMeasure.toMeasure_injective
      change S.BP (max s 0) μ = S.BP s μ
      rw [max_eq_left hs.le]
    unfold v
    rw [he]
    simp only [one_mul] at h
    exact h
  have he : S.updateLaw hd.le hf.1 = μ := ProbabilityMeasure.toMeasure_injective hf.2
  have hv (s : ℝ) (hs : 0 ≤ s) : v s = S.coupling (S.updateLaw hs hf.1) μ - a := by
    have h : S.updateLaw (t := max s 0) (le_max_right _ _) hf.1 = S.updateLaw hs hf.1 :=
      ProbabilityMeasure.toMeasure_injective (show S.BP (max s 0) μ = S.BP s μ by rw [max_eq_left hs])
    unfold v; rw [h]
  have htang : g d ≤ g t := by
    rcases le_total d t with h | h
    · apply Binary.slope_mono (f := g) (df := v) h (fun s hs => hder s (hd.trans_le hs.1))
      intro s hs
      have h₀ := hd.le.trans hs.1.le
      have hm := S.coupling_mono (S.density_order hf.1 hd.le h₀ hs.1.le) μ
      rw [he] at hm
      rw [hv s h₀]
      exact sub_nonneg.mpr hm
    · apply neg_le_neg_iff.mp
      apply Binary.slope_mono (f := fun s => -g s) (df := fun s => -v s)
        h (fun s hs => (hder s (ht.trans_le hs.1)).neg)
      intro s hs
      have h₀ := ht.le.trans hs.1.le
      have hm := S.coupling_mono (S.density_order hf.1 h₀ hd.le hs.2.le) μ
      rw [he] at hm
      rw [hv s h₀]
      exact neg_nonneg.mpr (sub_nonpos.mpr hm)
  unfold g a at htang
  simp only [potential,H_coupling]
  linarith


theorem F_support (ht : 0 < t) (hu : 0 < u) (hf : S.Fixed u μ) :
    S.potential u μ + (t-u)*S.H μ ≤ S.F t :=
  (S.fixed_support ht hu hf).trans (S.from_fixed ht.le hu.le hf)

theorem tangent_F (ht : 0 < t) (hu : 0 < u) (hf : S.Maximizes u μ) :
    S.F u + (t-u)*S.H μ ≤ S.F t := by
  rw [← hf.2]
  exact S.F_support ht hu hf.1

theorem F_mono (hu : 0 < u) (hut : u ≤ t) : S.F u ≤ S.F t := by
  obtain ⟨μ,hm⟩ := S.attained hu.le
  have hn : 0 ≤ S.H μ := div_nonneg (integral_nonneg fun v =>
    integral_nonneg fun w => Λ_nonneg (S.link_pos v w)) (by norm_num)
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hut) hn)).trans
    (S.tangent_F (hu.trans_le hut) hu hm)

theorem F_convex : ConvexOn ℝ (Set.Ioi (0:ℝ)) S.F := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have h : 0 < a*x+b*y := (convex_Ioi (0:ℝ)) hx hy ha hb hab
  obtain ⟨μ,hm⟩ := S.attained h.le
  have h1 := mul_le_mul_of_nonneg_left (S.tangent_F hx h hm) ha
  have h2 := mul_le_mul_of_nonneg_left (S.tangent_F hy h hm) hb
  simp only [smul_eq_mul]
  linear_combination h1 + h2 - (S.F (a*x+b*y) - (a*x+b*y)*S.H μ) * hab

end Visibility.SBM
