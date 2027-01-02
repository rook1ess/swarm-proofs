module

public import Astra.Trivial

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]
variable {k : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]

def hybrid (f g : X → ℝ) (s : Finset (Fin k)) (v : Fin k → X) :=
  ∏ j, if j ∈ s then f (v j) else g (v j)

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem hybrid_cont {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (s : Finset (Fin k)) :
    Continuous (hybrid f g s) := by
  unfold hybrid
  apply continuous_finsetProd
  intro j _
  by_cases hj : j ∈ s
  · simp only [ite_eq_left hj]; exact hf.comp (continuous_apply j)
  · simp only [ite_eq_right hj]; exact hg.comp (continuous_apply j)

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem hybrid_step {f g : X → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hf' : ∫ x, f x ∂μ = 1) (hg' : ∫ x, g x ∂μ = 1)
    {s : Finset (Fin k)} {i : Fin k} (hi : i ∉ s) :
    (∫ v, |hybrid f g (insert i s) v - hybrid f g s v| ∂Measure.pi (fun _ : Fin k => μ)) =
      ∫ x, |f x - g x| ∂μ := by
  let h := fun j (x : X) => if j = i then |f x - g x| else if j ∈ s then f x else g x
  have he (v : Fin k → X) : |hybrid f g (insert i s) v - hybrid f g s v| = ∏ j, h j (v j) := by
    let p := fun j : Fin k => if j ∈ s then f (v j) else g (v j)
    let q := fun j : Fin k => if j ∈ insert i s then f (v j) else g (v j)
    let r := fun j => h j (v j)
    have eq : ∏ j ∈ Finset.univ.erase i, q j = ∏ j ∈ Finset.univ.erase i, p j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [q,p,(Finset.mem_erase.mp hj).1]
    have er : ∏ j ∈ Finset.univ.erase i, r j = ∏ j ∈ Finset.univ.erase i, p j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [r,h,p,(Finset.mem_erase.mp hj).1]
    have hp : 0 ≤ ∏ j ∈ Finset.univ.erase i, p j := by
      apply Finset.prod_nonneg
      intro j _
      unfold p; split
      · exact (hf _).le
      · exact (hg _).le
    change |(∏ j, q j) - (∏ j, p j)| = ∏ j, r j
    rw [← Finset.prod_erase_mul _ p (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ q (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ r (Finset.mem_univ i), eq, er,
      ← mul_sub, abs_mul, abs_of_nonneg hp]
    simp [p,q,r,h,hi]
  simp only [he]
  rw [integral_fintype_prod_eq_prod h, Finset.prod_eq_single i]
  · simp [h]
  · intro j _ hj
    by_cases hs : j ∈ s <;> simp [h,hj,hs,hf',hg']
  · simp

theorem product_l1 {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hf' : ∫ x, f x ∂μ = 1) (hg' : ∫ x, g x ∂μ = 1) (k : ℕ) :
    (∫ v, |(∏ j, f (v j)) - (∏ j, g (v j))| ∂Measure.pi (fun _ : Fin k => μ)) ≤
      (k : ℝ) * ∫ x, |f x - g x| ∂μ := by
  let P := Measure.pi (fun _ : Fin k => μ)
  let H := hybrid (k := k) f g
  let D := ∫ x, |f x - g x| ∂μ
  have ht (s t : Finset (Fin k)) : Integrable (fun v => |H s v - H t v|) P :=
    compact_int (((hybrid_cont cf cg s).sub (hybrid_cont cf cg t)).abs)
  have h (s : Finset (Fin k)) : (∫ v, |H s v - H ∅ v| ∂P) ≤ (s.card : ℝ)*D := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hstep : ∫ v, |H (insert i s) v - H s v| ∂P = D :=
        hybrid_step hf hg hf' hg' hi
      calc
        _ ≤ ∫ v, |H (insert i s) v - H s v| + |H s v - H ∅ v| ∂P := by
          apply integral_mono (ht _ _) (Integrable.add (ht _ _) (ht _ _))
          exact fun v => abs_sub_le _ _ _
        _ ≤ _ := by
          rw [integral_add (ht _ _) (ht _ _), hstep, Finset.card_insert_of_notMem hi]
          push_cast
          linarith
  simpa only [H, P, hybrid, Finset.mem_univ, ↓reduceIte, Finset.notMem_empty, D,
    Finset.card_univ,Fintype.card_fin] using h Finset.univ

end Astra
