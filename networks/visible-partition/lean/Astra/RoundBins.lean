module

public import Astra.RoundTable

@[expose] public section
noncomputable section
namespace Astra.Scheme
open MeasureTheory FiniteLaw
variable {L : Type} [Fintype L] [DecidableEq L] [Nonempty L] {M H : ℕ}

omit [Nonempty L] [DecidableEq L] in
theorem cell_meas [NeZero M] (b : Code L M) : MeasurableSet {x : Msg L | encode M x = b} := by
  have he : {x : Msg L | encode M x = b} =
      ⋂ i, {x : Msg L | (M:ℝ)*x.val i ∈ Set.Ico ((b i).val:ℝ) (↑(b i).val+1)} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,funext_iff]
    exact forall_congr' fun i => Fin.ext_iff.trans
      (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) (x.property.1 i)))
  rw [he]
  exact MeasurableSet.iInter fun i =>
    (continuous_const.mul (coord_cont i)).measurable measurableSet_Ico

omit [Nonempty L] in
theorem bin_eval (M : ℕ) [NeZero M] (μ : Law L) (f : Code L M → ℝ) :
    Integrable (fun x => f (encode M x)) μ.toMeasure ∧
    (∫ x, f (encode M x) ∂μ.toMeasure) = ∑ b, μ.toMeasure.real {x | encode M x = b} * f b := by
  classical
  let g (b : Code L M) := Set.indicator {x : Msg L | encode M x = b} (fun _ => f b)
  have hi (b) : Integrable (g b) μ.toMeasure :=
    (integrable_const _).indicator (cell_meas b)
  have he (x : Msg L) : f (encode M x) = ∑ b, g b x := by
    rw [Finset.sum_eq_single (encode M x)]
    · simp [g]
    · intro b _ hb
      simp [g,Ne.symm hb]
    · simp
  simp_rw [he]
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun b _ => by
    unfold g
    rw [integral_indicator (cell_meas b),setIntegral_const,smul_eq_mul]


def bins (M : ℕ) [NeZero M] (μ : Law L) : FiniteLaw (Code L M) where
  weight b := μ.toMeasure.real {x | encode M x = b}
  nonneg _ := measureReal_nonneg
  total := by
    simpa only [integral_const,probReal_univ,one_smul,mul_one] using!
      (bin_eval M μ (fun _ => 1)).2.symm

omit [Nonempty L] in
theorem bin_integral (M : ℕ) [NeZero M] (μ : Law L) (f : Code L M → ℝ) :
    Integrable (fun x => f (encode M x)) μ.toMeasure ∧
    (∫ x, f (encode M x) ∂μ.toMeasure) = (bins M μ).expect f := bin_eval M μ f

end Astra.Scheme
