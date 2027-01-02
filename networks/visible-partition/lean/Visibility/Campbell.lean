module
public import Visibility.CanonicalPartitions

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
variable {L : Type*} [Fintype L] {μ : Law L} {t a : ℝ} {k : ℕ}

theorem sum_insertion (D : ∀ k : ℕ, Fin k → Children L k → ℝ)
    (hc : ∀ k i, Continuous (D k i)) {F : Observable L} (h : Moment μ t F a)
    (he : ∀ k (i : Fin (k+1)) (v : Children L k),
      ∫ u, D (k+1) i (insertChild i u v) ∂μ.toMeasure = F k v) :
    Moment μ t (fun k v => ∑ i, D k i v) (t*a) := by
  refine ⟨fun _ => continuous_finsetSum _ fun _ _ => hc _ _,?_⟩
  have hi (k : ℕ) (i : Fin (k+1)) :
      ∫ v, D (k+1) i v ∂draws μ (k+1) = ∫ v, F k v ∂draws μ k := by
    apply (separate_child (fun _ => μ) i (hc _ i)).trans
    exact integral_congr_ae (Eventually.of_forall (he k i))
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Finset.univ_eq_empty,Finset.sum_empty,integral_zero,
    mul_zero,sub_zero]
  refine (h.sum.mul_left t).congr_fun ?_
  intro k
  rw [integral_finsetSum _ (fun i _ => compact_int (hc (k+1) i))]
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc]
  rw [mul_comm (pois t (k+1)) _,pois_next]

def childrenSum (f : L → ℝ) (v : Children L k) := ∑ i, linearTest f (v i)

theorem childrenSum_cont (f : L → ℝ) : Continuous (childrenSum (k := k) f) :=
  continuous_finsetSum _ fun _ _ => (linear_cont f).comp (continuous_apply _)

theorem childrenSum_insert (i : Fin (k+1)) (u : Msg L) (v : Children L k) (f : L → ℝ) :
    childrenSum f (insertChild i u v) = linearTest f u + childrenSum f v := by
  rw [childrenSum,Fin.sum_univ_succAbove _ i]
  simp [insertChild,childrenSum]

namespace SBM
variable (M : SBM L) (f : L → ℝ)

def response (μ : Law L) (a : L) :=
  ∫ u, M.field a u * linearTest f u ∂μ.toMeasure

def noise (μ : Law L) (a : L) :=
  ∫ u, M.field a u * (linearTest f u)^2 ∂μ.toMeasure

theorem star_first (hm : M.HasPrior μ) (t : ℝ) (a : L) :
    Moment μ t (fun _ v => M.star t a v * childrenSum f v)
      (t * (M.response f μ a * M.prior.weight a)) := by
  let D := fun k (i : Fin k) (v : Children L k) => M.star t a v * linearTest f (v i)
  have hc (k) (i) : Continuous (D k i) := (M.star_cont t a).mul
    ((linear_cont f).comp (continuous_apply _))
  have hh (k) (i : Fin (k+1)) (v : Children L k) :
      ∫ u, D (k+1) i (insertChild i u v) ∂μ.toMeasure = M.response f μ a * M.star t a v := by
    have eq (u) : D (k+1) i (insertChild i u v) =
        (M.field a u * linearTest f u) * M.star t a v := by
      unfold D
      rw [M.star_insert]
      simp only [insertChild,Fin.insertNth_apply_same]
      ring
    simp only [eq,integral_mul_const,response]
  have he := sum_insertion D hc ((M.star_moment hm t a).scale (M.response f μ a)) hh
  exact he.congr (fun _ _ => by simp only [D,childrenSum,Finset.mul_sum]) rfl

theorem star_second (hm : M.HasPrior μ) (t : ℝ) (a : L) :
    Moment μ t (fun _ v => M.star t a v * (childrenSum f v)^2)
      (M.prior.weight a * (t*M.noise f μ a + t^2*(M.response f μ a)^2)) := by
  let D := fun k (i : Fin k) (v : Children L k) =>
    M.star t a v * linearTest f (v i) * childrenSum f v
  have hc (k) (i) : Continuous (D k i) :=
    ((M.star_cont t a).mul ((linear_cont f).comp (continuous_apply _))).mul (childrenSum_cont _)
  have hh (k) (i : Fin (k+1)) (v : Children L k) :
      ∫ u, D (k+1) i (insertChild i u v) ∂μ.toMeasure =
        M.noise f μ a * M.star t a v + M.response f μ a * (M.star t a v * childrenSum f v) := by
    have eq (u) : D (k+1) i (insertChild i u v) =
        (M.field a u * (linearTest f u)^2) * M.star t a v +
        (M.field a u * linearTest f u) * (M.star t a v * childrenSum f v) := by
      unfold D
      rw [M.star_insert,childrenSum_insert]
      simp only [insertChild,Fin.insertNth_apply_same]
      ring
    have h₁ := (compact_int (μ := μ.toMeasure)
      ((M.field_cont a).mul ((linear_cont f).pow 2))).mul_const (M.star t a v)
    have h₂ := (compact_int (μ := μ.toMeasure)
      ((M.field_cont a).mul (linear_cont f))).mul_const (M.star t a v * childrenSum f v)
    simp only [eq]
    erw [integral_add h₁ h₂,integral_mul_const,integral_mul_const]
    rfl
  have he := sum_insertion D hc (((M.star_moment hm t a).scale (M.noise f μ a)).add
    ((M.star_first f hm t a).scale (M.response f μ a))) hh
  apply he.congr
  · intro k v
    unfold D
    rw [← Finset.sum_mul,← Finset.mul_sum]
    change M.star t a v * childrenSum f v * childrenSum f v = _
    ring
  · ring

end SBM
end Visibility
