module
public import Visibility.MarkSum

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {s h : ℝ}

theorem two_bound (x y : M.Domain) {b : ℝ} (ht : 0 ≤ s) (hb : ∀ a c, M.kernel a c ≤ b)
    (f : C(Msg L,ℝ)) (k j : ℕ) :
    ‖(MarkTest.site M s f).two x.val y.val k j‖ ≤ exp s * b^(k+j) * ‖f‖ := by
  have he (v : Children L k) (w : Children L j) :=
    M.test_envelope ht hb f (Fin.append v w)
  have hi (v : Children L k) := norm_integral_le_of_norm_le_const (μ := draws y.val j)
    (f := fun w => M.test s f (Fin.append v w)) (Eventually.of_forall (he v))
  simp only [probReal_univ,mul_one] at hi
  have hu := norm_integral_le_of_norm_le_const (μ := draws x.val k)
    (f := fun v => ∫ w, M.test s f (Fin.append v w) ∂draws y.val j) (Eventually.of_forall hi)
  simp only [probReal_univ,mul_one] at hu
  exact hu

theorem merge_marks (x y : M.Domain) (r : Portion) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hr : (s+h)*r.val = s) (f : C(Msg L,ℝ)) :
    HasSum (fun k => pois s k * ∑' j, pois h j *
      (MarkTest.site M (s+h) f).two x.val y.val k j)
      (∫ v, f v ∂M.BP (s+h) (M.blend r y x).val) := by
  let F := MarkTest.site M (s+h) f
  let u := fun ij : ℕ × ℕ => pois s ij.1 * (pois h ij.2 * F.two x.val y.val ij.1 ij.2)
  obtain ⟨b,_,hb⟩ := M.bound
  have hu : Summable u := by
    have major := summable_mul_of_summable_norm (pois_geom s b).norm
      ((pois_geom h b).mul_right (exp (s+h) * ‖f‖)).norm
    refine Summable.of_norm_bounded major ?_
    rintro ⟨k,j⟩
    simp only [u,norm_mul,Real.norm_of_nonneg (pois_nonneg hs _),
      Real.norm_of_nonneg (pois_nonneg hh _)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (M.two_bound x y (add_nonneg hs hh) hb f k j)
      (pois_nonneg hh j)) (pois_nonneg hs k)).trans_eq
    rw [pow_add]; ring
  have hv : ∑' p, u p = ∫ v, f v ∂M.BP (s+h) (M.blend r y x).val := by
    let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
    rw [← e.tsum_eq u]
    refine (e.summable_iff.mpr hu).tsum_sigma.trans ?_
    rw [← (M.series (add_nonneg hs hh) (M.blend r y x).property f.continuous).sum.tsum_eq]
    apply tsum_congr
    intro n
    change _ = pois (s+h) n * F.one (M.blend r y x).val n
    rw [F.split_pois x y r s h hr, MarkTest.diagTerm,← Finset.sum_finset_coe,tsum_fintype]
    rfl
  rw [← hv,hu.tsum_prod]
  simpa only [u,tsum_mul_left] using hu.prod.hasSum

theorem additional_marks (x y : M.Domain) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (f : C(Msg L,ℝ)) (hf : Supported f) (k : ℕ) :
    (∫ v, M.test s f v ∂draws x.val k) ≤ ∑' j,
      pois h j * (MarkTest.site M (s+h) f).two x.val y.val k j := by
  obtain ⟨b,_,hb⟩ := M.bound
  have hc := fun j => M.added_cont (k := k) y.val s h f j
  have hy := fun j (v : Children L k) => M.added_bound y.val hs hh hb f j v
  have hmj := (pois_geom h b).mul_right (exp (s+h)*b^k*‖f‖)
  have hu := continuous_tsum hc hmj hy
  apply (integral_mono (compact_int (M.test_cont s f.continuous)) (compact_int hu)
    (fun v => M.added_lower y.property hs hh f hf v)).trans_eq
  rw [integral_series hc hmj hy]
  apply tsum_congr
  intro j
  unfold added
  rw [integral_const_mul]
  rfl

theorem add_order (x y : M.Domain) (r : Portion) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hr : (s+h)*r.val = s) :
    M.iterateBP hs x ≤ M.iterateBP (add_nonneg hs hh) (M.blend r y x) := by
  intro f hf
  let g : C(Msg L,ℝ) := ⟨f,hf.1⟩
  have hr' := M.merge_marks x y r hs hh hr g
  have hl := (M.series hs x.property hf.1).sum
  change (∫ u, f u ∂M.BP s x.val) ≤ ∫ u, g u ∂M.BP (s+h) (M.blend r y x).val
  rw [← hl.tsum_eq,← hr'.tsum_eq]
  exact hl.summable.tsum_le_tsum (fun k =>
    mul_le_mul_of_nonneg_left (M.additional_marks x y hs hh g hf k) (pois_nonneg hs k))
    hr'.summable

theorem mixed_order (x y : M.Domain) (r : Portion) {t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s ≤ t) (hr : t*r.val = s) :
    M.iterateBP hs x ≤ M.iterateBP ht (M.blend r y x) := by
  have he : s+(t-s) = t := by ring
  have h' := M.add_order x y r hs (sub_nonneg.mpr hst) (by rw [he,hr])
  simpa only [he] using h'

end SBM
end Visibility
