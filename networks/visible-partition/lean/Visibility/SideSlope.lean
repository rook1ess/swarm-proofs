module
public import Visibility.SideDerivative

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real
namespace Side
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L)

theorem uniform_site (R : ℝ) (j : ℕ) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ k (s : ℝ), s ∈ Set.Icc (0 : ℝ) R → ∀ μ : Law L,
      ‖pois s k * W.site M s μ (k+j)‖ ≤ a k := by
  obtain ⟨b,hb,hu⟩ := M.bound
  obtain ⟨a,ha,h⟩ := M.uniform_site R j
  let f := (⟨W.cost,W.cost_cont⟩ : C(Msg L,ℝ))
  refine ⟨_,ha.add ((pois_geom R b).mul_right (exp R * exp R * b^j * ‖f‖)),?_⟩
  intro k s hs μ
  rw [W.site_decomp,mul_add]
  apply (norm_add_le _ _).trans
  apply add_le_add (h k s hs μ)
  rw [norm_mul,Real.norm_of_nonneg (pois_nonneg hs.1 k)]
  apply le_trans (mul_le_mul (pois_major hs k) (M.test_bound hu hs.1 μ f (k+j))
    (norm_nonneg _) ((pois_nonneg hs.1 _).trans (pois_major hs k)))
  apply le_trans (b := exp R * pois R k * (exp R * b^(k+j) * ‖f‖))
  · apply mul_le_mul_of_nonneg_left _ ((pois_nonneg hs.1 _).trans (pois_major hs k))
    have hh := hs.2
    gcongr
  · rw [pow_add]
    exact le_of_eq (by ring)

theorem uniform_delta (R : ℝ) (μ : Law L) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ k (s : ℝ), s ∈ Set.Icc (0 : ℝ) R →
      ‖W.delta M μ s k‖ ≤ a k := by
  obtain ⟨u,hu,hu'⟩ := W.uniform_site M R 1
  obtain ⟨v,hv,hv'⟩ := M.uniform_test R ⟨W.test (M.probe μ),W.test_cont (M.probe_cont μ)⟩
  refine ⟨_,((lag_sum hu.hasSum).summable.add hu).add hv,?_⟩
  intro k s hs
  have hl : ‖lag (W.flux M μ s) k‖ ≤ lag u k := by
    cases k with
    | zero => simp [lag]
    | succ k => exact hu' k _ hs μ
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add hl (hu' k s hs μ))) (hv' k s hs μ))

theorem flux_summable (μ : Law L) {t : ℝ} (ht : 0 ≤ t) : Summable (W.flux M μ t) := by
  obtain ⟨u,hu,hu'⟩ := W.uniform_site M t 1
  exact Summable.of_norm_bounded hu fun k => hu' k t ⟨ht,le_rfl⟩ μ

/-- Density derivative after the two compensator terms cancel. -/
theorem psi_deriv {μ : Law L} {t : ℝ} (ht : 0 < t) (hm : M.HasPrior μ) :
    HasDerivAt (fun s => W.psi M s μ) (M.coupling (W.update M ht.le hm) μ) t := by
  let R := t + 1
  obtain ⟨u,hu,hb⟩ := W.uniform_delta M R μ
  have ht' : t ∈ Set.Ioo (0:ℝ) R := ⟨ht,lt_add_one _⟩
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo 0 R).isPreconnected
    (g := fun k s => pois s k * W.site M s μ k) (g' := fun k s => W.delta M μ s k)
    (fun k s _ => W.term_deriv M hm s k)
    (fun k s h => hb k s (Set.Ioo_subset_Icc_self h)) ht'
    (W.site_sum M ht.le μ).summable ht'
  have hf := (W.flux_summable M μ ht.le).hasSum
  have hi : HasSum (W.inc M μ t) (M.coupling (W.update M ht.le hm) μ) := W.marginal_sum M ht.le hm μ
  have hs : HasSum (W.delta M μ t) _ := ((lag_sum hf).sub hf).add hi
  rw [hs.tsum_eq,sub_self,zero_add] at hd
  simpa only [psi,pois_expect] using hd

end Side
end Visibility
