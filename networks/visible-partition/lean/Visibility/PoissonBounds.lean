module
public import Visibility.SiteDerivative

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real

theorem pois_major {R s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) R) (k : ℕ) :
    pois s k ≤ exp R * pois R k := by
  unfold pois
  rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  have he : exp (-s) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
  exact (mul_le_of_le_one_left (div_nonneg (pow_nonneg hs.1 _) (Nat.cast_nonneg _)) he).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 k) (Nat.cast_nonneg _))

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L)

theorem uniform_site (R : ℝ) (j : ℕ) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ k (s : ℝ), s ∈ Set.Icc (0 : ℝ) R → ∀ μ : Law L,
      ‖pois s k * M.site s μ (k+j)‖ ≤ a k := by
  obtain ⟨b,hb,hu⟩ := M.bound
  let a := fun k => exp R * (pois R k * (b^2)^k * (exp R^2 * (b^2)^j) + pois R k)
  have ha : Summable a :=
    (((pois_geom R (b^2)).mul_right _).add (pois_total R).summable).mul_left _
  refine ⟨a,ha,?_⟩
  intro k s hs μ
  rw [norm_mul,Real.norm_of_nonneg (pois_nonneg hs.1 k)]
  apply le_trans (mul_le_mul (pois_major hs k) (M.site_bound hu hs.1 μ (k+j))
    (norm_nonneg _) ((pois_nonneg hs.1 _).trans (pois_major hs k)))
  apply le_trans (b := exp R * pois R k * (exp R ^ 2 * (b^2)^(k+j) + 1))
  · apply mul_le_mul_of_nonneg_left _ ((pois_nonneg hs.1 _).trans (pois_major hs k))
    have h := hs.2
    gcongr
  · unfold a
    rw [pow_add]; exact le_of_eq (by ring)

theorem uniform_test (R : ℝ) (f : C(Msg L,ℝ)) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ k (s : ℝ), s ∈ Set.Icc (0 : ℝ) R → ∀ μ : Law L,
      ‖pois s k * ∫ v, M.test s f v ∂draws μ k‖ ≤ a k := by
  obtain ⟨b,hb,hu⟩ := M.bound
  refine ⟨_,(pois_geom R b).mul_right (exp R * exp R * ‖f‖),?_⟩
  intro k s hs μ
  rw [norm_mul,Real.norm_of_nonneg (pois_nonneg hs.1 k)]
  apply le_trans (mul_le_mul (pois_major hs k) (M.test_bound hu hs.1 μ f k)
    (norm_nonneg _) ((pois_nonneg hs.1 _).trans (pois_major hs k)))
  apply le_trans (b := exp R * pois R k * (exp R * b^k * ‖f‖))
  · apply mul_le_mul_of_nonneg_left _ ((pois_nonneg hs.1 _).trans (pois_major hs k))
    have h := hs.2
    gcongr
  · exact le_of_eq (by ring)

theorem uniform_delta (R : ℝ) (μ : Law L) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ k (s : ℝ), s ∈ Set.Icc (0 : ℝ) R →
      ‖M.delta μ s k‖ ≤ a k := by
  obtain ⟨u,hu,hu'⟩ := M.uniform_site R 1
  obtain ⟨v,hv,hv'⟩ := M.uniform_test R ⟨M.probe μ,M.probe_cont μ⟩
  refine ⟨_,((lag_sum hu.hasSum).summable.add hu).add hv,?_⟩
  intro k s hs
  have hl : ‖lag (M.flux μ s) k‖ ≤ lag u k := by
    cases k with
    | zero => simp [lag]
    | succ k => exact hu' k _ hs μ
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add hl (hu' k s hs μ))) (hv' k s hs μ))

theorem flux_summable (μ : Law L) {t : ℝ} (ht : 0 ≤ t) : Summable (M.flux μ t) := by
  obtain ⟨u,hu,hu'⟩ := M.uniform_site t 1
  exact Summable.of_norm_bounded hu fun k => hu' k t ⟨ht,le_rfl⟩ μ

/-- Density derivative after the two compensator terms cancel. -/
theorem psi_deriv {μ : Law L} {t : ℝ} (ht : 0 < t) (hm : M.HasPrior μ) :
    HasDerivAt (fun s => M.psi s μ) (M.coupling (M.updateLaw ht.le hm) μ) t := by
  let R := t + 1
  obtain ⟨u,hu,hb⟩ := M.uniform_delta R μ
  have ht' : t ∈ Set.Ioo (0:ℝ) R := ⟨ht,lt_add_one _⟩
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo 0 R).isPreconnected
    (g := fun k s => pois s k * M.site s μ k) (g' := fun k s => M.delta μ s k)
    (fun k s _ => M.term_deriv hm s k)
    (fun k s h => hb k s (Set.Ioo_subset_Icc_self h)) ht'
    (M.site_sum ht.le μ).summable ht'
  have hf := (M.flux_summable μ ht.le).hasSum
  have hi : HasSum (M.inc μ t) (M.coupling (M.updateLaw ht.le hm) μ) := M.marginal_sum ht.le hm μ
  have hs : HasSum (M.delta μ t) _ := ((lag_sum hf).sub hf).add hi
  rw [hs.tsum_eq,sub_self,zero_add] at hd
  simpa only [psi,pois_expect] using hd

end SBM
end Visibility
