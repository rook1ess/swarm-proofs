module

public import Astra.Gap

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter

theorem pois_bound {R t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) R) (k : ℕ) :
    pois t k ≤ Real.exp R * pois R k := by
  unfold pois
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  exact (mul_le_of_le_one_left (div_nonneg (pow_nonneg ht.1 _) (Nat.cast_nonneg _)) he).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 k) (Nat.cast_nonneg _))

theorem pois_cont (k : ℕ) : Continuous (fun t => pois t k) := by unfold pois; fun_prop

abbrev Domain (L : Type*) [Fintype L] (R : ℝ) := Set.Icc (0 : ℝ) R × Balanced L

namespace Sym
variable {L : Type*} [Fintype L] [Nonempty L] (S : Sym L)

def jointBP (R : ℝ) (x : Domain L R) := S.iterateBP x.1.property.1 x.2
def jointΦ (R : ℝ) (x : Domain L R) := S.Φ x.1.val x.2.val

theorem jointBP_cont (R : ℝ) : Continuous (S.jointBP R) := by
  unfold jointBP iterateBP
  apply Continuous.subtype_mk
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  let g := fun k (x : Domain L R) => pois x.1.val k *
    ∫ v, S.norm v * f (S.root v) ∂draws x.2.val k
  have he (x : Domain L R) :
      (∫ v, f v ∂(S.bpLaw x.1.property.1 x.2.property).toMeasure) =
        ∑' k, g k x := S.bp_int x.1.property.1 x.2.property f.continuous
  simp only [he]
  apply continuous_tsum (f := g) _
    (((pois_total R).summable.mul_left (Real.exp R)).mul_right ‖f‖)
  · intro k x
    unfold g
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pois_nonneg x.1.property.1 k)]
    exact mul_le_mul (pois_bound x.1.property k) (S.tilted_bound x.2 f k) (norm_nonneg _)
      ((pois_nonneg x.1.property.1 k).trans (pois_bound x.1.property k))
  · intro k
    have hc : Continuous (fun v : Children L k => S.norm v * f (S.root v)) :=
      S.norm_cont.mul (f.continuous.comp S.root_cont)
    exact ((pois_cont k).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((draws_cont hc).comp (continuous_subtype_val.comp continuous_snd))

theorem jointψ_cont (R : ℝ) :
    Continuous (fun x : Domain L R => S.ψ x.1.val x.2.val) := by
  let g := fun k (x : Domain L R) => pois x.1.val k * S.site x.2.val k
  simp only [ψ,pois_expect]
  apply continuous_tsum (f := g) _
    (((pois_mean R).summable.mul_right (Real.log S.upper)).mul_left (Real.exp R))
  · intro k x
    unfold g
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pois_nonneg x.1.property.1 _)
      (S.site_nonneg _ _)),mul_assoc (pois R k),← mul_assoc (Real.exp R)]
    exact mul_le_mul (pois_bound x.1.property k) (S.site_upper x.2.property k)
      (S.site_nonneg _ _) ((pois_nonneg x.1.property.1 k).trans (pois_bound x.1.property k))
  · intro k
    have hc : Continuous (fun v : Children L k => Λ (S.norm v)) :=
      ((S.norm_cont.mul (S.norm_cont.log fun v => (S.norm_pos v).ne')).sub S.norm_cont).add
        continuous_const
    exact ((pois_cont k).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((draws_cont hc).comp (continuous_subtype_val.comp continuous_snd))

theorem jointΦ_cont (R : ℝ) : Continuous (S.jointΦ R) := by
  have hv : Continuous (fun x : Domain L R => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (S.jointψ_cont R).sub (((continuous_subtype_val.comp continuous_fst).div_const 2).mul
    (S.coupling_continuous.comp (hv.prodMk hv)))

end Sym
end Astra
