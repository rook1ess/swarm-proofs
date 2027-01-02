module
public import Visibility.SideOrbit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real
namespace Side
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L)
  {k : ℕ} {μ : Law L}

theorem factor_deriv (t : ℝ) (v : Children L k) (y : Y) :
    HasDerivAt (fun s => W.factor M s v y)
      (W.factor M t v y * (1-linearTest M.degree (W.message M t v y))) t := by
  simp_rw [W.factor_sum M _ v y]
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (M.star_deriv t a v).const_mul ((W.kernel a).weight y / W.base.weight y)).congr_deriv
  have he : W.factor M t v y * linearTest M.degree (W.message M t v y) =
      ∑ a, M.degree a * (((W.kernel a).weight y / W.base.weight y) * M.star t a v) := by
    rw [linearTest,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_left_comm,W.factor_type]
  rw [← W.factor_sum M t v y,mul_sub,mul_one,he,W.factor_sum M t v y,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem node_deriv (t : ℝ) (v : Children L k) :
    HasDerivAt (fun s => W.node M s v) (-W.drift M t v) t := by
  unfold node drift expect
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro y _
  apply (((deriv_Λ (W.factor_pos M t v y)).comp t
    (W.factor_deriv M t v y)).const_mul (W.base.weight y)).congr_deriv
  ring

theorem site_partial (μ : Law L) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => W.site M s μ k) (∫ v, -W.drift M t v ∂draws μ k) t := by
  let I := Set.Icc (t-1) (t+1)
  have hc : IsCompact (I ×ˢ (Set.univ : Set (Children L k))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (W.drift_joint M).neg.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s (v : Children L k) => W.node M s v)
    (F' := fun s v => -W.drift M s v) (μ := draws μ k)
    (show I ∈ 𝓝 t from Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (W.node_cont M s).aestronglyMeasurable)
    (compact_int (W.node_cont M t)) (W.drift_cont M t).neg.aestronglyMeasurable
    (Eventually.of_forall fun v s hs => hB (s,v) ⟨hs,Set.mem_univ _⟩)
    (integrable_const B) (Eventually.of_forall fun v s _ => W.node_deriv M s v)).2

theorem site_deriv (hm : M.HasPrior μ) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => W.site M s μ k)
      (W.site M t μ k - W.site M t μ (k+1) + W.marginalSite M t μ μ k) t := by
  have he : W.site M t μ (k+1) =
      (∫ v, W.baseNode M t v ∂draws μ k) + W.marginalSite M t μ μ k :=
    W.mixed_insert M t (fun _ => μ) 0 hm
  apply (W.site_partial M μ t k).congr_deriv
  rw [he,integral_neg]
  unfold baseNode
  rw [integral_add (compact_int (W.node_cont M t)) (compact_int (W.drift_cont M t))]
  unfold site
  ring

def flux (μ : Law L) (t : ℝ) (k : ℕ) := pois t k * W.site M t μ (k+1)
def inc (μ : Law L) (t : ℝ) (k : ℕ) := pois t k * W.marginalSite M t μ μ k
def delta (μ : Law L) (t : ℝ) (k : ℕ) :=
  lag (W.flux M μ t) k - W.flux M μ t k + W.inc M μ t k

theorem term_deriv (hm : M.HasPrior μ) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => pois s k * W.site M s μ k) (W.delta M μ t k) t := by
  apply ((pois_deriv t k).mul (W.site_deriv M hm t k)).congr_deriv
  cases k <;> simp only [delta,lag,flux,inc] <;> ring

end Side
end Visibility
