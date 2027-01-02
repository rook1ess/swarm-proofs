module
public import Visibility.DensityOrder
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real

def lag (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => a k

theorem lag_sum {a : ℕ → ℝ} {r : ℝ} (ha : HasSum a r) : HasSum (lag a) r := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [lag] using ha

theorem pois_deriv (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => pois s k) (lag (pois t) k - pois t k) t := by
  have h := (hasDerivAt_neg t).exp.mul ((hasDerivAt_pow k t).div_const (k.factorial : ℝ))
  apply h.congr_deriv
  cases k with
  | zero => simp [lag,pois]
  | succ k =>
    simp only [lag,pois,Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul]
    have hn : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
    ring

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {k : ℕ} {μ : Law L}

theorem star_joint (a : L) : Continuous (fun z : ℝ × Children L k => M.star z.1 a z.2) := by
  unfold star
  exact (continuous_const.mul ((continuous_fst.neg.mul continuous_const).rexp)).mul
    (continuous_finsetProd _ fun i _ =>
      (M.field_cont a).comp ((continuous_apply i).comp continuous_snd))

theorem mass_joint : Continuous (fun z : ℝ × Children L k => M.mass z.1 z.2) :=
  continuous_finsetSum _ fun a _ => M.star_joint a

theorem root_joint : Continuous (fun z : ℝ × Children L k => M.root z.1 z.2) :=
  Continuous.subtype_mk (continuous_pi fun a => (M.star_joint a).div
    M.mass_joint fun _ => (M.mass_pos _ _).ne') _

theorem drift_joint : Continuous (fun z : ℝ × Children L k => M.drift z.1 z.2) :=
  (M.mass_joint.mul (M.mass_joint.log fun z => (M.mass_pos z.1 z.2).ne')).mul
    (((linear_cont M.degree).comp M.root_joint).sub continuous_const)

theorem star_deriv (t : ℝ) (a : L) (v : Children L k) :
    HasDerivAt (fun s => M.star s a v) ((1-M.degree a) * M.star t a v) t := by
  unfold star
  apply (((((hasDerivAt_neg t).mul_const (M.degree a-1)).exp).const_mul
    (M.prior.weight a)).mul_const _).congr_deriv
  ring

theorem mass_deriv (t : ℝ) (v : Children L k) : HasDerivAt (fun s => M.mass s v)
    (M.mass t v * (1-linearTest M.degree (M.root t v))) t := by
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => M.star_deriv t a v).congr_deriv
  have he : M.mass t v * linearTest M.degree (M.root t v) =
      ∑ a, M.degree a * M.star t a v := by
    rw [linearTest,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_left_comm,M.root_weight]
  rw [mul_sub,mul_one,he]
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib,mass]

theorem lambda_deriv (t : ℝ) (v : Children L k) :
    HasDerivAt (fun s => Λ (M.mass s v)) (-M.drift t v) t := by
  apply ((deriv_Λ (M.mass_pos t v)).comp t (M.mass_deriv t v)).congr_deriv
  unfold drift
  ring

theorem site_partial (μ : Law L) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => M.site s μ k) (∫ v, -M.drift t v ∂draws μ k) t := by
  let I := Set.Icc (t-1) (t+1)
  have hc : IsCompact (I ×ˢ (Set.univ : Set (Children L k))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn M.drift_joint.neg.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s (v : Children L k) => Λ (M.mass s v))
    (F' := fun s v => -M.drift s v) (μ := draws μ k)
    (show I ∈ 𝓝 t from Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (M.lambda_mass_cont s).aestronglyMeasurable)
    (compact_int (M.lambda_mass_cont t)) (M.drift_cont t).neg.aestronglyMeasurable
    (Eventually.of_forall fun v s hs => hB (s,v) ⟨hs,Set.mem_univ _⟩)
    (integrable_const B) (Eventually.of_forall fun v s _ => M.lambda_deriv s v)).2

theorem site_deriv (hm : M.HasPrior μ) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => M.site s μ k)
      (M.site t μ k - M.site t μ (k+1) + M.marginalSite t μ μ k) t := by
  have he : M.site t μ (k+1) =
      (∫ v, M.baseSite t v ∂draws μ k) + M.marginalSite t μ μ k :=
    M.mixed_insert t (fun _ => μ) 0 hm
  apply (M.site_partial μ t k).congr_deriv
  rw [he,integral_neg]
  unfold baseSite
  rw [integral_add (compact_int (M.lambda_mass_cont t)) (compact_int (M.drift_cont t))]
  unfold site
  ring

def flux (μ : Law L) (t : ℝ) (k : ℕ) := pois t k * M.site t μ (k+1)
def inc (μ : Law L) (t : ℝ) (k : ℕ) := pois t k * M.marginalSite t μ μ k
def delta (μ : Law L) (t : ℝ) (k : ℕ) :=
  lag (M.flux μ t) k - M.flux μ t k + M.inc μ t k

theorem term_deriv (hm : M.HasPrior μ) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => pois s k * M.site s μ k) (M.delta μ t k) t := by
  apply ((pois_deriv t k).mul (M.site_deriv hm t k)).congr_deriv
  cases k <;> simp only [delta,lag,flux,inc] <;> ring

end SBM
end Visibility
