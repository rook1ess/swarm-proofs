module
public import Visibility.StarProjection
public import Visibility.SmallKL

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open NoiseFloor Function Real Astra.Binary Dissipation
namespace SBM
variable {L U : Type*} [Fintype L] [Fintype U] (M : SBM L) (N : SBM U)
  {n : ℕ} {t s u d b : ℝ}

def graphAverage (t : ℝ) (F : Graph n → ℝ) (x : Labels n L) :=
  (M.channel t x).expect F

theorem edit_covariance (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (sm : Small (t/n) b) (F : Graph n → ℝ) (x : Labels n L) (a : L) (i : Fin n) :
    M.graphAverage t F (update x i a) - M.graphAverage t F x =
    (M.channel t x).covariance (M.editLR t x a i) F := by
  have hv := M.inside hd hw sm.pos sm.sparse
  have h := M.edit_stars hd sm.top hw sm.pos sm.sparse x a
  rw [graphAverage,graphAverage,covariance,M.law_product,M.law_product,
    density_expect (hv x) (hv (update x i a))]
  have he : (NoiseFloor.product (M.probabilities t x)).expect (M.editLR t x a i) = 1 := h.mean i
  rw [he,one_mul]
  rfl

theorem label_step (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (sm : Small (t/n) b) (F : Graph n → ℝ) (x : Labels n L) (a : L) :
    ∑ i, plus (M.graphAverage t F) i x a ≤
      2 * (2*exp (2*t*b^2/d)) * (M.channel t x).covariance F F := by
  have h := M.edit_stars hd sm.top hw sm.pos sm.sparse x a
  have he := star_projection (by positivity) h F
  rw [M.law_product]
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro i _
  rw [plus,jump,M.edit_covariance hd hw sm,M.law_product]
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le (le_abs_self _) (abs_nonneg _))

theorem latent_variance (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (sm : Small (t/n) b) (F : Graph n → ℝ) :
    (M.iid n).covariance (M.graphAverage t F) (M.graphAverage t F) ≤
      4* (2*exp (2*t*b^2/d)) * (M.iid n).expect (fun x => (M.channel t x).covariance F F) := by
  have : Nonempty L := M.inhabited
  let V := fun x => (M.channel t x).covariance F F
  let K := 2*exp (2*t*b^2/d)
  let G := M.graphAverage t F
  let P := fun _ : Fin n => M.prior
  apply (variance_aux P G Finset.univ
    (fun _ _ e => congrArg G (funext fun i => e i (Finset.mem_univ _)))).trans
  have he (x) : M.prior.expect (fun a => ∑ i, plus G i x a) ≤ 2*K*V x :=
    (expect_mono M.prior (M.label_step hd hw sm F x)).trans_eq (expect_const _ _)
  have hh := expect_mono (pi P) he
  simp only [expect_mul_left,expect_fintype_sum] at hh
  rw [← Finset.mul_sum]
  change 2 * (∑ i, (pi P).expect fun x => M.prior.expect (plus G i x)) ≤
    4*K*(pi P).expect V
  linarith only [hh]

theorem mixture_variance (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (sm : Small (t/n) b) (F : Graph n → ℝ) :
    (M.law n t).covariance F F ≤
    (1+8*exp (2*t*b^2/d)) * (M.iid n).expect (fun x => (M.channel t x).covariance F F) := by
  have h : (M.law n t).covariance F F =
      (M.joint n t).covariance (fun z => F z.2) (fun z => F z.2) := by
    simp only [covariance,Model.law,Model.joint,output_expect,expect_bind]
  rw [h,Model.joint,variance_bind]
  have hh := M.latent_variance hd hw sm F
  unfold graphAverage at hh
  linarith only [hh]

end SBM
end Visibility
