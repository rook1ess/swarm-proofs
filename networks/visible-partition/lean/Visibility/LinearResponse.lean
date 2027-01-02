module
public import Visibility.Campbell

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
variable {L : Type*} [Fintype L] {μ ν : Law L}

def energy (f : L → ℝ) (μ : Law L) := ∫ u, (linearTest f u)^2 ∂μ.toMeasure

theorem energy_cont (f : L → ℝ) : Continuous (energy f) := law_cont ((linear_cont f).pow 2)

theorem energy_nonneg (f : L → ℝ) (μ : Law L) : 0 ≤ energy f μ :=
  integral_nonneg fun _ => sq_nonneg _

theorem energy_mono (f : L → ℝ) (h : Astra.Refines μ ν) : energy f μ ≤ energy f ν :=
  h _ (supported_sq f)

namespace SBM
variable (M : SBM L) (f : L → ℝ) {t : ℝ}

def Eigen (e : ℝ) := ∀ b, ∑ a, M.prior.weight a * f a * M.kernel a b = e * f b

theorem energy_test (ht : 0 ≤ t) (hm : M.HasPrior μ) (c : ℝ) :
    2*c * (∑ a, f a * (t * (M.response f μ a * M.prior.weight a))) -
    c^2 * (∑ a, M.prior.weight a * (t*M.noise f μ a + t^2*(M.response f μ a)^2)) ≤
    energy f (M.updateLaw ht hm) := by
  have h₁ := Moment.total (fun a => (M.star_first f hm t a).scale (f a))
  have h₂ := Moment.total (fun a => M.star_second f hm t a)
  have h₃ := M.series ht hm ((linear_cont f).pow 2)
  apply ((h₁.scale (2*c)).sub (h₂.scale (c^2))).mono h₃ ht
  intro k v
  have he : (∑ a, f a * (M.star t a v * childrenSum f v)) =
      M.mass t v * linearTest f (M.root t v) * childrenSum f v := by
    rw [linearTest,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm (M.mass t v),M.root_weight]
    ring
  change _ ≤ M.mass t v * (linearTest f (M.root t v))^2
  rw [he,← Finset.sum_mul]
  change 2*c * _ - c^2 * (M.mass t v * _) ≤ _
  linarith [mul_nonneg (M.mass_pos t v).le
    (sq_nonneg (linearTest f (M.root t v) - c*childrenSum f v))]

theorem eigen_response {e : ℝ} (he : M.Eigen f e) (μ : Law L) (t : ℝ) :
    (∑ a, f a * (t * (M.response f μ a * M.prior.weight a))) = t * e * energy f μ := by
  have h (a) : f a * (t * (M.response f μ a * M.prior.weight a)) =
      t * (M.prior.weight a * f a) * M.response f μ a := by ring
  have hp (u : Msg L) : ∑ a, M.prior.weight a * f a * M.field a u = e * linearTest f u := by
    simp only [field,linearTest,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul,he]
  simp only [h]
  simp only [response,← integral_const_mul]
  rw [← integral_finsetSum _ (f := fun a u => t*(M.prior.weight a*f a)*(M.field a u * linearTest f u)) (fun a _ =>
    (compact_int ((M.field_cont a).mul (linear_cont f))).const_mul _),energy,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change (∑ a, t*(M.prior.weight a*f a)*(M.field a u*linearTest f u)) = _
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [show (∑ a, t*M.prior.weight a*f a*M.field a u) = t * _ from
    (Finset.sum_congr rfl (fun a _ => by ring : ∀ a ∈ Finset.univ,
      t*M.prior.weight a*f a*M.field a u = t*(M.prior.weight a*f a*M.field a u))).trans
      (Finset.mul_sum _ _ _).symm, hp]
  ring

theorem noise_bound {D : ℝ} (hD : ∀ a, M.degree a ≤ D) (μ : Law L) :
    (∑ a, M.prior.weight a * M.noise f μ a) ≤ D * energy f μ := by
  have hp (u : Msg L) : (∑ a, M.prior.weight a * M.field a u) ≤ D := by
    have he : ∑ a, M.prior.weight a * M.field a u = ∑ b, M.degree b * u.val b := by
      simp only [field,linearTest,degree,expect,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
        rw [M.symmetric a b,mul_assoc]
    rw [he,← linear_const D u]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hD a) (u.property.1 a)
  simp only [noise,← integral_const_mul]
  rw [← integral_finsetSum _ (f := fun a u => M.prior.weight a * (M.field a u * (linearTest f u)^2)) (fun a _ =>
    (compact_int ((M.field_cont a).mul ((linear_cont f).pow 2))).const_mul _),energy,
    ← integral_const_mul]
  apply integral_mono (compact_int _) (compact_int _)
  · intro u
    simpa only [Finset.sum_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hp u)
      (sq_nonneg (linearTest f u))
  · exact continuous_finsetSum _ fun a _ => continuous_const.mul
      ((M.field_cont a).mul ((linear_cont f).pow 2))
  · exact continuous_const.mul ((linear_cont f).pow 2)

end SBM
end Visibility
