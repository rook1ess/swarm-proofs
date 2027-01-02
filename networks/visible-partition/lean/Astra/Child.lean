module

public import Astra.Polarization

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter

variable {L : Type*} [Fintype L] {k : ℕ}

def independent (m : Fin k → Law L) := Measure.pi (fun i => (m i).toMeasure)
instance independent_prob (m : Fin k → Law L) : IsProbabilityMeasure (independent m) := by
  unfold independent; infer_instance

def insertChild (i : Fin (k+1)) (u : Msg L) (v : Children L k) : Children L (k+1) :=
  Fin.insertNth i u v

theorem separate_child (m : Fin (k+1) → Law L) (i : Fin (k+1))
    {f : Children L (k+1) → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂independent m) =
      ∫ v, ∫ u, f (insertChild i u v) ∂(m i).toMeasure ∂independent (m ∘ i.succAbove) := by
  let M := fun j => (m j).toMeasure
  have hp := (measurePreserving_piFinSuccAbove M i).symm
  have hi : Integrable f (independent m) := compact_int hf
  unfold independent
  rw [← hp.integral_comp',integral_prod_symm]
  · simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk]
    rfl
  · exact (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi

theorem coor_int (m : Fin (k+1) → Law L) (i : Fin (k+1))
    {f : Children L (k+1) → ℝ} (hf : Continuous f) :
    Integrable (fun v => ∫ u, f (insertChild i u v) ∂(m i).toMeasure)
      (independent (m ∘ i.succAbove)) := by
  have hp := (measurePreserving_piFinSuccAbove (fun j => (m j).toMeasure) i).symm
  have hi : Integrable f (independent m) := compact_int hf
  have hh := ((hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi).integral_prod_right
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Function.comp_apply] at hh
  exact hh

namespace Sym
variable (S : Sym L) [Nonempty L]

omit [Nonempty L] in
theorem branch_insert (i : Fin (k+1)) (a : L) (u : Msg L) (v : Children L k) :
    S.branch a (insertChild i u v) = S.row a u * S.branch a v := by
  unfold branch insertChild
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

omit [Nonempty L] in
theorem norm_insert (i : Fin (k+1)) (u : Msg L) (v : Children L k) :
    S.norm (insertChild i u v) = S.norm (Fin.cons u v : Children L (k+1)) := by
  unfold norm
  simp only [branch_insert]
  simp only [branch, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem root_insert (i : Fin (k+1)) (u : Msg L) (v : Children L k) :
    S.root (insertChild i u v) = S.root (Fin.cons u v : Children L (k+1)) := by
  apply Subtype.ext
  funext a
  change S.branch _ _ / (_ * S.norm _) = S.branch _ _ / (_ * S.norm _)
  rw [norm_insert,branch_insert]
  simp only [branch, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

omit [Nonempty L] in
theorem row_linear [DecidableEq L] (a : L) (u : Msg L) :
    linearTest (W S.r a) u = S.row a u := by
  have he (b : L) : W S.r a b * u.val b =
      (1-S.r)*u.val b + (if a = b then S.r*qreal L*u.val b else 0) := by
    unfold W C
    split <;> ring
  simp only [linearTest, he, Finset.sum_add_distrib, ← Finset.mul_sum, u.property.2,
    Fintype.sum_ite_eq]
  unfold row; ring

def tested (f : Msg L → ℝ) (v : Children L k) := S.norm v * f (S.root v)

theorem tested_cont {f : Msg L → ℝ} (h : Continuous f) :
    Continuous (S.tested (k := k) f) :=
  S.norm_cont.mul (h.comp S.root_cont)

theorem tested_linear [DecidableEq L] (c : L → ℝ) (i : Fin (k+1)) (v : Children L k) (u : Msg L) :
    linearTest (fun b => ∑ a, c a*(S.branch a v/qreal L)*W S.r a b) u =
      S.tested (linearTest c) (insertChild i u v) := by
  have he (a : L) : ∑ b, c a*(S.branch a v/qreal L)*W S.r a b*u.val b =
      c a*(S.branch a v/qreal L)*S.row a u := by
    simp only [mul_assoc,← Finset.mul_sum]
    rw [← S.row_linear a u]; rfl
  unfold linearTest tested
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [he,mul_left_comm,root_weight,branch_insert]
  ring

theorem tested_supported {f : Msg L → ℝ} (hf : Supported f)
    (i : Fin (k+1)) (v : Children L k) :
    Supported (fun u => S.tested f (insertChild i u v)) := by
  classical
  constructor
  · have hc : Continuous (fun u : Msg L => insertChild i u v) := by
      apply continuous_pi
      intro j
      refine Fin.succAboveCases i ?_ (fun a => ?_) j
      · simp only [insertChild, Fin.insertNth_apply_same]
        exact continuous_id
      · simp only [insertChild, Fin.insertNth_apply_succAbove]
        exact continuous_const
    exact (S.tested_cont hf.1).comp hc
  · intro u
    obtain ⟨c,he,hle⟩ := hf.2 (S.root (insertChild i u v))
    refine ⟨fun b => ∑ a, c a*(S.branch a v/qreal L)*W S.r a b,?_,?_⟩
    · rw [S.tested_linear, tested, he]; rfl
    · intro z
      rw [S.tested_linear]
      exact mul_le_mul_of_nonneg_left (hle _) (S.norm_pos _).le

end Sym
end Astra
