module

public import Astra.Child

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter

variable {L : Type*} [Fintype L] {k : ℕ}

def mixChild (m p : Fin k → Law L) (s : Finset (Fin k)) (i : Fin k) :=
  if i ∈ s then p i else m i

theorem child_rest (m p : Fin (k+1) → Law L) (s : Finset (Fin (k+1)))
    (i : Fin (k+1)) :
    mixChild m p (insert i s) ∘ i.succAbove = mixChild m p s ∘ i.succAbove := by
  funext j
  simp [mixChild,i.succAbove_ne]

theorem tensor_order {m p : Fin (k+1) → Law L} (hm : ∀ i, Refines (m i) (p i))
    {f : Children L (k+1) → ℝ} (hf : Continuous f)
    (hs : ∀ i (v : Children L k), Supported (fun u => f (insertChild i u v))) :
    (∫ z, f z ∂independent m) ≤ ∫ z, f z ∂independent p := by
  let K := mixChild m p
  have h (s : Finset (Fin (k+1))) :
      (∫ z, f z ∂independent m) ≤ ∫ z, f z ∂independent (K s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show K ∅ = m by funext j; simp [K,mixChild]]
    | @insert i s hi ih =>
      apply ih.trans
      have hr : K (insert i s) ∘ i.succAbove = K s ∘ i.succAbove := child_rest m p s i
      have hj := coor_int (K (insert i s)) i hf
      rw [hr] at hj
      rw [separate_child (K s) i hf, separate_child (K (insert i s)) i hf,hr]
      apply integral_mono (coor_int _ i hf) hj
      intro v
      simp only [K,mixChild,hi,Finset.mem_insert_self,↓reduceIte]
      exact hm i _ (hs i v)
  simpa only [show K Finset.univ = p by funext j; simp [K,mixChild]] using h Finset.univ

namespace Sym
variable (S : Sym L) [Nonempty L] {μ ν : Law L} {t : ℝ}

theorem test_order {m p : Fin k → Law L} (hm : ∀ i, Refines (m i) (p i))
    {f : Msg L → ℝ} (hf : Supported f) :
    (∫ z, S.tested f z ∂independent m) ≤ ∫ z, S.tested f z ∂independent p := by
  cases k with
  | zero =>
    rw [show m = p by funext i; exact Fin.elim0 i]
  | succ k => exact tensor_order hm (S.tested_cont hf.1) (S.tested_supported hf)

theorem leaf_order (h : Refines μ ν) {f : Msg L → ℝ} (hf : Supported f) (k : ℕ) :
    (∫ z, S.tested f z ∂draws μ k) ≤ ∫ z, S.tested f z ∂draws ν k :=
  S.test_order (m := fun _ => μ) (p := fun _ => ν) (fun _ => h) hf

theorem test_series (ht : 0 ≤ t) (hm : Centered μ)
    {f : Msg L → ℝ} (hf : Continuous f) :
    HasSum (fun k => pois t k * ∫ z, S.tested f z ∂draws μ k)
      (∫ u, f u ∂S.BP t μ) := by
  let g : C(Msg L,ℝ) := ⟨f,hf⟩
  have h : Summable (fun k => pois t k * ∫ z, S.tested f z ∂draws μ k) := by
    refine Summable.of_norm_bounded ((pois_total t).summable.mul_right ‖g‖) ?_
    intro k
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pois_nonneg ht k)]
    exact mul_le_mul_of_nonneg_left (S.tilted_bound ⟨μ,hm⟩ g k) (pois_nonneg ht k)
  rw [S.bp_int ht hm hf]
  exact h.hasSum

theorem bp_mono (ht : 0 ≤ t) (hm : Centered μ) (hn : Centered ν) (h : Refines μ ν) :
    Refines (S.bpLaw ht hm) (S.bpLaw ht hn) := by
  intro f hf
  have hl := S.test_series ht hm hf.1
  have hr := S.test_series ht hn hf.1
  change (∫ u, f u ∂S.BP t μ) ≤ ∫ u, f u ∂S.BP t ν
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  exact hl.summable.tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (S.leaf_order h hf i) (pois_nonneg ht i)) hr.summable

theorem coord_integral (hm : Centered μ) (c : L → ℝ) :
    ∫ v, linearTest c v ∂μ.toMeasure = linearTest c (origin L) := by
  unfold linearTest
  rw [integral_finsetSum _ (f := fun a (v : Msg L) => c a * v.val a)
    (fun a _ => (compact_int (coord_cont _)).const_mul _)]
  simp only [integral_const_mul,hm _,origin]

theorem origin_le (hm : Centered μ) : Refines (trivialLaw L) μ := by
  intro f hf
  obtain ⟨c,he,hle⟩ := hf.2 (origin L)
  change (∫ u, f u ∂Measure.dirac (origin L)) ≤ _
  rw [integral_dirac,← he,← coord_integral hm]
  exact integral_mono (compact_int (linear_cont c)) (compact_int hf.1) hle

theorem leaf_increases (hm : Centered μ) {f : Msg L → ℝ} (hf : Supported f) (k : ℕ) :
    (∫ z, S.tested f z ∂draws μ k) ≤ ∫ z, S.tested f z ∂draws μ (k+1) := by
  let m := fun _ : Fin (k+1) => μ
  rw [show draws μ (k+1) = independent m from rfl,
    separate_child m 0 (S.tested_cont hf.1)]
  apply integral_mono (compact_int (S.tested_cont hf.1)) (coor_int m 0 (S.tested_cont hf.1))
  intro v
  have h := origin_le hm _ (S.tested_supported hf 0 v)
  change (∫ u, S.tested f (insertChild 0 u v) ∂Measure.dirac (origin L)) ≤ _ at h
  rw [integral_dirac] at h
  have he : S.norm (insertChild 0 (origin L) v) = S.norm v := by
    rw [norm_insert, norm_cons, link_origin, mul_one]
  have hu : S.root (insertChild 0 (origin L) v) = S.root v := by
    apply Subtype.ext
    funext a
    simp only [root,he,branch_insert,row_origin,one_mul]
  simp only [tested,he,hu] at h
  exact h

end Sym
end Astra
