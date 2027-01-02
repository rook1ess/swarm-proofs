module
public import Visibility.RateLocalQuad
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Finitely many linear functionals of the hidden part control all of them. -/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}

omit [Fintype C] [DecidableEq C] in
theorem soft_net {η : ℝ} (hη : 0 < η) : ∃ S : Finset C(Msg L,ℝ), (∀ f ∈ S, Soft 1 f) ∧
    ∀ f : C(Msg L,ℝ), Soft 1 f → ∃ g ∈ S, ∀ u, |f u-g u| ≤ η := by
  classical
  let A : Set (BoundedContinuousFunction (Msg L) ℝ) := {f | Soft 1 f}
  have hc : IsClosed A := by
    have h₁ : A = (⋂ u : Msg L, {f | |f u| ≤ 1}) ∩
        ⋂ u : Msg L, ⋂ v : Msg L, {f | |f u-f v| ≤ 1*distance₁ u v} := by
      ext f
      simp only [A,Soft,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    have he (u : Msg L) : Continuous fun f : BoundedContinuousFunction (Msg L) ℝ => f u :=
      (continuous_apply u).comp BoundedContinuousFunction.continuous_coe
    rw [h₁]
    exact (isClosed_iInter fun u => isClosed_le (he u).abs continuous_const).inter
      (isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_le ((he u).sub (he v)).abs continuous_const)
  have hE : Equicontinuous ((↑) : A → Msg L → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hd : Continuous fun u : Msg L => distance₁ x u :=
      dist_cont.comp (continuous_const.prodMk continuous_id)
    have h₀ : ∀ᶠ u in 𝓝 x, distance₁ x u < ε := by
      have h := hd.tendsto x
      rw [dist_self'] at h
      exact h.eventually (gt_mem_nhds hε)
    filter_upwards [h₀] with u hu f
    rw [Real.dist_eq]
    have h₁ := f.2.2 x u
    rw [one_mul] at h₁
    exact h₁.trans_lt hu
  have hK : IsCompact A := BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-1) 1)
    isCompact_Icc A hc (fun f x hf => abs_le.mp (hf.1 x)) hE
  obtain ⟨t,ht,hf,hcov⟩ := hK.finite_cover_balls hη
  let back : BoundedContinuousFunction (Msg L) ℝ → C(Msg L,ℝ) := fun f => f.toContinuousMap
  refine ⟨hf.toFinset.image back,?_,?_⟩
  · intro f hfS
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hfS
    exact ht (hf.mem_toFinset.mp hg)
  · intro f hs
    have hm : BoundedContinuousFunction.mkOfCompact f ∈ A := hs
    obtain ⟨g,hg,hgd⟩ := Set.mem_iUnion₂.mp (hcov hm)
    refine ⟨back g,Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hg),fun u => ?_⟩
    have h₁ := (BoundedContinuousFunction.dist_coe_le_dist (f := BoundedContinuousFunction.mkOfCompact f)
      (g := g) u).trans (Metric.mem_ball.mp hgd).le
    rwa [Real.dist_eq] at h₁

/-- A finite family controls every linear functional with coefficients of size one. -/
theorem linear_net (M : SBM L) (π : Grouping L C) {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset (L → C(Msg L,ℝ)), (∀ χ ∈ S, ∀ a, Soft 1 (χ a)) ∧
      ∀ (μ : Law L) (ψ : L → C(Msg L,ℝ)), (∀ a, Soft 1 (ψ a)) →
        |∫ u, lin M π ψ u ∂μ.toMeasure| ≤
          (∑ χ ∈ S, |∫ u, lin M π χ u ∂μ.toMeasure|)+η*inner M π μ := by
  classical
  obtain ⟨T,hT,hn⟩ := soft_net (L := L) hη
  refine ⟨Fintype.piFinset fun _ => T,fun χ hχ a => hT _ (Fintype.mem_piFinset.mp hχ a),?_⟩
  intro μ ψ hψ
  choose g hg hgd using fun a => hn (ψ a) (hψ a)
  have h₁ : |∫ u, lin M π g u ∂μ.toMeasure| ≤
      ∑ χ ∈ Fintype.piFinset fun _ => T, |∫ u, lin M π χ u ∂μ.toMeasure| :=
    Finset.single_le_sum (f := fun χ => |∫ u, lin M π χ u ∂μ.toMeasure|)
      (fun _ _ => abs_nonneg _) (Fintype.mem_piFinset.mpr hg)
  have h₂ : |∫ u, (lin M π ψ u-lin M π g u) ∂μ.toMeasure| ≤ η*inner M π μ := by
    have h := rough_integral (M := M) (π := π) μ (f := fun u => lin M π ψ u-lin M π g u)
      ((lin M π ψ).continuous.sub (lin M π g).continuous) (r := η) (s := 0) (fun u => by
        rw [lin_apply,lin_apply,← Finset.sum_sub_distrib]
        simp only [← mul_sub]
        have h₃ := one_sum (hide_rough (M := M) (π := π) u).le (fun a => hgd a u) hη.le
        linarith)
    linarith
  rw [integral_sub (compact_int (lin M π ψ).continuous) (compact_int (lin M π g).continuous)] at h₂
  have h₃ := abs_sub_abs_le_abs_sub (∫ u, lin M π ψ u ∂μ.toMeasure) (∫ u, lin M π g u ∂μ.toMeasure)
  linarith

end Inside
end Visibility
