module
public import Visibility.Ascent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Finset
theorem pois_add (s t : ℝ) (n : ℕ) :
    (∑ ij ∈ antidiagonal n, pois s ij.1 * pois t ij.2) = pois (s+t) n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => pois s i * pois t j),
    pois,add_pow, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Nat.choose_mul_factorial_mul_factorial
    (Nat.le_of_lt_succ (mem_range.mp hi))
  have he : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial :=
    by exact_mod_cast h
  have h₁ : (0:ℝ) < i.factorial := by positivity
  have h₂ : (0:ℝ) < (n-i).factorial := by positivity
  have h₃ : (0:ℝ) < n.factorial := by positivity
  simp only [pois,neg_add,Real.exp_add]
  field_simp
  rw [← he]
  ring

theorem poisson_superpose {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (a : ℕ → ℝ) {b C : ℝ} (ha : ∀ k, ‖a k‖ ≤ C * b^k) :
    HasSum (fun k => pois s k * ∑' j, pois h j * a (k+j))
      (∑' n, pois (s+h) n * a n) := by
  let u := fun ij : ℕ × ℕ => pois s ij.1 * (pois h ij.2 * a (ij.1+ij.2))
  have hu : Summable u := by
    have major := summable_mul_of_summable_norm (pois_geom s b).norm
      ((pois_geom h b).mul_right C).norm
    refine Summable.of_norm_bounded major ?_
    rintro ⟨k,j⟩
    simp only [u,norm_mul,Real.norm_of_nonneg (pois_nonneg hs _),
      Real.norm_of_nonneg (pois_nonneg hh _)]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ha (k+j)) (pois_nonneg hh j)) (pois_nonneg hs k)).trans_eq
    rw [pow_add]; ring
  have he (n : ℕ) : ∑ p ∈ antidiagonal n, u p = pois (s+h) n * a n := by
    rw [← pois_add, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    simp only [u,mem_antidiagonal.mp hij,mul_assoc]
  have hv : ∑' p, u p = ∑' n, pois (s+h) n * a n := by
    let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
    rw [← e.tsum_eq u]
    refine (e.summable_iff.mpr hu).tsum_sigma.trans ?_
    apply tsum_congr
    intro n
    rw [← he n,← Finset.sum_finset_coe,tsum_fintype]
    rfl
  rw [← hv,hu.tsum_prod]
  simpa only [u,tsum_mul_left] using hu.prod.hasSum

variable {L : Type*} [Fintype L] {k j : ℕ}

theorem append_cont :
    Continuous (fun z : Children L k × Children L j => Fin.append z.1 z.2) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact (continuous_apply a).comp continuous_fst
  · simp only [Fin.append_right]
    exact (continuous_apply b).comp continuous_snd

theorem append_integral (μ : Law L) {f : Children L (k+j) → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂draws μ (k+j)) =
      ∫ v, ∫ w, f (Fin.append v w) ∂draws μ j ∂draws μ k := by
  let A := fun _ : Fin k ⊕ Fin j => Msg L
  let B := fun _ : Fin (k+j) => Msg L
  let E := (MeasurableEquiv.sumPiEquivProdPi A).symm.trans
    (MeasurableEquiv.piCongrLeft B finSumFinEquiv)
  have hp : MeasurePreserving E ((draws μ k).prod (draws μ j)) (draws μ (k+j)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin j => μ.toMeasure)).symm.trans
      (measurePreserving_piCongrLeft (fun _ : Fin (k+j) => μ.toMeasure) finSumFinEquiv)
  have he (z : Children L k × Children L j) : E z = Fin.append z.1 z.2 := by
    funext i
    obtain ⟨x,rfl⟩ := (finSumFinEquiv (m := k) (n := j)).surjective i
    unfold E
    rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
    cases x with
    | inl a => rw [finSumFinEquiv_apply_left,Fin.append_left]; rfl
    | inr b => rw [finSumFinEquiv_apply_right,Fin.append_right]; rfl
  rw [← hp.integral_comp']
  simp only [he]
  exact integral_prod (fun z => f (Fin.append z.1 z.2)) (compact_int (hf.comp append_cont))

end Visibility
