module

public import Astra.Iteration

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter

variable {L : Type*} [Fintype L] [DecidableEq L]

def vertex (a : L) : Msg L := ⟨fun b => if a = b then 1 else 0,
  fun b => by dsimp only; split <;> norm_num, by simp⟩

def reveal (L : Type*) [Fintype L] [DecidableEq L] [Nonempty L] : Law L :=
  ⟨ENNReal.ofReal (qreal L)⁻¹ • Measure.sum (fun a : L => Measure.dirac (vertex a)), by
    constructor
    rw [smul_apply, Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ,nsmul_eq_mul,
      mul_one, smul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_pos.mpr (qpos L)).le]
    change ENNReal.ofReal ((qreal L)⁻¹ * qreal L) = _
    rw [inv_mul_cancel₀ (qpos L).ne', ENNReal.ofReal_one]⟩

variable [Nonempty L]

theorem reveal_int (f : Msg L → ℝ) :
    (∫ u, f u ∂(reveal L).toMeasure) = (∑ a, f (vertex a))/qreal L := by
  change (∫ u, f u ∂(ENNReal.ofReal (qreal L)⁻¹ •
    Measure.sum (fun a : L => Measure.dirac (vertex a)))) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr (qpos L)).le,
    Measure.sum_fintype, integral_finsetSum_measure (fun a _ => integrable_dirac (by simp))]
  simp only [integral_dirac,smul_eq_mul,div_eq_inv_mul]

theorem reveal_centered : Centered (reveal L) := by
  intro a
  rw [reveal_int]
  simp [vertex]

theorem refines_reveal {μ : Law L} (hm : Centered μ) : Refines μ (reveal L) := by
  intro f hf
  let b := fun i : L => f (vertex i)
  have h (u : Msg L) : f u ≤ linearTest b u := by
    obtain ⟨c,hc,hl⟩ := hf.2 u
    rw [← hc]
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_right _ (u.property.1 a)
    simpa [linearTest,vertex,mul_ite,b] using hl (vertex a)
  apply (integral_mono (compact_int hf.1) (compact_int (linear_cont b)) h).trans_eq
  rw [Sym.coord_integral hm,reveal_int]
  simp only [linearTest,b,origin,← Finset.sum_mul,div_eq_mul_inv]

theorem reveal_ne [Nontrivial L] : reveal L ≠ trivialLaw L := by
  let a : L := Classical.arbitrary L
  let f := fun v : Msg L => v.val a * v.val a
  have hf : (∫ v, f v ∂(reveal L).toMeasure) = (qreal L)⁻¹ := by
    rw [reveal_int]
    simp [f,vertex]
  intro he
  rw [he] at hf
  change (∫ v, f v ∂Measure.dirac (origin L)) = _ at hf
  rw [integral_dirac] at hf
  change (qreal L)⁻¹ * (qreal L)⁻¹ = (qreal L)⁻¹ at hf
  have h : (qreal L)⁻¹ = 1 := mul_left_cancel₀ (inv_pos.mpr (qpos L)).ne'
    (hf.trans (mul_one _).symm)
  have := inv_eq_one.mp h
  linarith [qlarge L]

namespace Sym
variable (S : Sym L) {μ : Law L}

omit [Nonempty L] in
theorem vertex_link (a : L) (v : Msg L) : S.link (vertex a) v = S.row a v := by
  simp [link_rows,vertex,ite_mul]

theorem reveal_coupling (μ : Law L) :
    S.coupling (reveal L) μ =
      (∑ a, ∫ v, Λ (S.row a v) ∂μ.toMeasure) / qreal L := by
  rw [coupling,reveal_int]
  simp only [vertex_link]

omit [DecidableEq L] in
theorem branch_entropy (hm : Centered μ) (a : L) (k : ℕ) :
    (∫ v, Λ (S.branch a v) ∂draws μ k) =
      (k : ℝ) * ∫ v, Λ (S.row a v) ∂μ.toMeasure := by
  have hi (j : ℕ) : Continuous (fun v : Children L j => Λ (S.branch a v)) := by
    have hc := S.branch_cont (k := j) a
    exact ((hc.mul (hc.log fun v => (S.branch_pos _ _).ne')).sub hc).add continuous_const
  have hr : Continuous (fun v => Λ (S.row a v)) := by
    have hc := S.row_cont a
    exact ((hc.mul (hc.log fun v => (S.row_pos _ _).ne')).sub hc).add continuous_const
  induction k with
  | zero => simp [branch]
  | succ k ih =>
    have he (z : Children L k) :
        (∫ u, Λ (S.branch a (Fin.cons u z : Children L (k+1))) ∂μ.toMeasure) =
          Λ (S.branch a z) + S.branch a z * ∫ u, Λ (S.row a u) ∂μ.toMeasure := by
      have h (u : Msg L) : S.branch a (Fin.cons u z : Children L (k+1)) =
          S.branch a z * S.row a u := by
        simp only [branch,Fin.prod_univ_succ,Fin.cons_succ,Fin.cons_zero,mul_comm]
      simp only [h, Λ_mul (S.branch_pos _ _) (S.row_pos _ _)]
      have h₁ : Integrable (fun u => S.row a u - 1) μ.toMeasure :=
        (compact_int (S.row_cont a)).sub (integrable_const _)
      have h₂ : Integrable (fun u => Λ (S.branch a z) + S.branch a z*Λ (S.row a u))
          μ.toMeasure := (integrable_const _).add ((compact_int hr).const_mul _)
      rw [integral_add h₂ (h₁.const_mul _), integral_add (integrable_const _)
        ((compact_int hr).const_mul _), integral_const_mul,integral_const_mul,
        integral_sub (compact_int (S.row_cont _)) (integrable_const _),S.row_mean hm]
      simp
    rw [draws_cons μ k (hi _)]
    simp only [he]
    rw [integral_add (compact_int (hi k)) ((compact_int (S.branch_cont _)).mul_const _),
      ih,integral_mul_const, S.branch_mean hm]
    push_cast
    ring

end Sym
end Astra
