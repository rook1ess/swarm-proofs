module
public import Visibility.BinaryCritical

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real

namespace Critical
variable {μ : Law Bool} {k : ℕ}

theorem star_eq (a : Bool) (v : Children Bool k) :
    model.star 4 a v = 1/2 * ∏ i, model.field a (v i) := by
  rw [SBM.star,half,degree_one]; simp

theorem star_mean (hm : model.HasPrior μ) (a : Bool) (k : ℕ) :
    (∫ v, model.star 4 a v ∂draws μ k) = 1/2 := by
  simp only [star_eq,integral_const_mul,draws]
  rw [integral_fintype_prod_eq_pow (model.field a),model.field_mean hm,degree_one]
  simp

def term (a : Bool) (u : Msg Bool) :=
  model.field a u * (log (model.field true u) - log (model.field false u))

theorem term_cont (a : Bool) : Continuous (term a) :=
  (model.field_cont a).mul (((model.field_cont true).log fun u =>
    (model.field_pos true u).ne').sub ((model.field_cont false).log fun u =>
      (model.field_pos false u).ne'))

theorem info_add (v : Children Bool k) (u : Msg Bool) :
    info (insertChild 0 u v) =
      (model.star 4 true v * model.field true u - model.star 4 false v * model.field false u) *
        (log (model.star 4 true v) - log (model.star 4 false v)) +
      (model.star 4 true v * term true u - model.star 4 false v * term false u) := by
  simp only [info,symKL,model.star_insert,log_mul (model.star_pos _ _ _).ne'
    (model.field_pos _ _).ne',term]
  ring

theorem info_extra (hm : model.HasPrior μ) (v : Children Bool k) :
    (∫ u, info (insertChild 0 u v) ∂μ.toMeasure) = info v +
      (model.star 4 true v * (∫ u, term true u ∂μ.toMeasure) -
       model.star 4 false v * (∫ u, term false u ∂μ.toMeasure)) := by
  let x := model.star 4 true v
  let y := model.star 4 false v
  have h1 := (compact_int (μ := μ.toMeasure) (model.field_cont true)).const_mul x
  have h2 := (compact_int (μ := μ.toMeasure) (model.field_cont false)).const_mul y
  have h3 := (compact_int (μ := μ.toMeasure) (term_cont true)).const_mul x
  have h4 := (compact_int (μ := μ.toMeasure) (term_cont false)).const_mul y
  simp only [info_add]
  erw [integral_add ((h1.sub h2).mul_const _) (h3.sub h4),integral_mul_const,
    integral_sub h1 h2,integral_sub h3 h4]
  simp only [integral_const_mul,model.field_mean hm,degree_one,mul_one,info,symKL,x,y]

theorem score_split (μ : Law Bool) :
    (∫ u, score u ∂μ.toMeasure) =
      ((∫ u, term true u ∂μ.toMeasure) - ∫ u, term false u ∂μ.toMeasure)/2 := by
  rw [← integral_sub (compact_int (term_cont true)) (compact_int (term_cont false)),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with u
  unfold score symKL term
  ring

theorem info_mean (hm : model.HasPrior μ) (k : ℕ) :
    (∫ v, info v ∂draws μ k) = k * ∫ u, score u ∂μ.toMeasure := by
  induction k with
  | zero =>
    simp [info,star_eq,symKL]
  | succ k ih =>
    let a := ∫ u, term true u ∂μ.toMeasure
    let b := ∫ u, term false u ∂μ.toMeasure
    have h1 := (compact_int (μ := draws μ k) (model.star_cont 4 true)).mul_const a
    have h2 := (compact_int (μ := draws μ k) (model.star_cont 4 false)).mul_const b
    have he : (∫ v, info v ∂draws μ (k+1)) =
        ∫ v, ∫ u, info (insertChild 0 u v) ∂μ.toMeasure ∂draws μ k :=
      separate_child (fun _ => μ) 0 info_cont
    rw [he]
    simp only [info_extra hm]
    erw [integral_add (compact_int info_cont) (h1.sub h2),integral_sub h1 h2,
      integral_mul_const,integral_mul_const,star_mean hm,star_mean hm,ih,score_split]
    push_cast
    ring

theorem gap_sum (hμ : model.Fixed 4 μ) :
    HasSum (fun k => pois 4 k * ∫ v, (info v / 4 - model.test 4 score v) ∂draws μ k) 0 := by
  have hl := ((pois_mean 4).mul_right (∫ u, score u ∂μ.toMeasure)).div_const 4
  have hr := (model.series (by norm_num : (0:ℝ) ≤ 4) hμ.1 score_cont).sum
  rw [hμ.2] at hr
  have h := hl.sub hr
  simp only [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),sub_self] at h
  refine h.congr_fun ?_
  intro k
  rw [integral_sub ((compact_int info_cont).div_const _) (compact_int (model.test_cont 4 score_cont)),
    integral_div,info_mean hμ.1]
  ring

/-- No symmetry of the candidate fixed law is imposed. -/
theorem critical_same (hm : model.Fixed 4 μ) (a b : Bool) : model.Same μ a b := by
  have hs := gap_sum hm
  have hn (k : ℕ) (v : Children Bool k) : 0 ≤ info v / 4 - model.test 4 score v :=
    sub_nonneg.mpr (info_gap v).1
  have hp (k : ℕ) : 0 ≤ pois 4 k * ∫ v, (info v / 4 - model.test 4 score v) ∂draws μ k :=
    mul_nonneg (pois_nonneg (by norm_num) k) (integral_nonneg (hn k))
  have h1 := le_antisymm ((hs.summable.le_tsum 1 (fun k _ => hp k)).trans_eq hs.tsum_eq) (hp 1)
  have h0 := (mul_eq_zero.mp h1).resolve_left (by unfold pois; positivity)
  intro u hu
  let v : Children Bool 1 := fun _ => u
  have hz := zero_on_support ((info_cont.div_const 4).sub (model.test_cont 4 score_cont))
    (hn 1) h0 (children_mem (v := v) (fun _ => hu))
  have hh := (info_gap v).2 (sub_eq_zero.mp hz).symm
  simp only [star_eq,Fin.prod_univ_one,v] at hh
  have he : model.field true u = model.field false u := by linarith
  cases a <;> cases b <;> first | rfl | exact he | exact he.symm

def collapse : Grouping Bool (Fin 1) := ⟨fun _ => 0,fun _ => ⟨true,Subsingleton.elim _ _⟩⟩

theorem one_class (μ : Law Bool) (hμ : model.Fixed 4 μ) : model.Classes collapse μ :=
  fun a b => ⟨fun _ => critical_same hμ a b,fun _ => Subsingleton.elim _ _⟩

def erased := model.quotient collapse

theorem critical_quotient :
    model.Equitable collapse ∧ erased.F 4 = model.F 4 ∧ erased.rightSlope 4 = model.rightSlope 4 := by
  obtain ⟨μ,hμ⟩ := model.top_exists (by norm_num : (0:ℝ) ≤ 4)
  have hc := one_class μ hμ.1.1
  have he := model.classes_equitable collapse (by norm_num) hμ.1.1 hc
  exact ⟨he,(model.derivative_test collapse (by norm_num) he).mpr ⟨μ,hμ,fun a b => (hc a b).mp⟩⟩

theorem null_intensity (a b : Fin 1) : 4 * erased.kernel a b = 4 := by
  have h := model.quotient_degree collapse critical_quotient.1 true
  rw [degree_one] at h
  have he : ∀ c, erased.kernel (collapse.val true) c = erased.kernel a b := by
    intro c
    rw [Subsingleton.elim c b,Subsingleton.elim (collapse.val true) a]
  change erased.prior.expect (erased.kernel (collapse.val true)) = 1 at h
  rw [funext he,expect_const] at h
  rw [h,mul_one]

theorem coarsest :
    SBM.Coarsest (model.byValue 4) (⊤ : Setoid Bool) ∧
    SBM.Coarsest (model.byBoth 4) (⊤ : Setoid Bool) := by
  obtain ⟨he,hv,hh⟩ := critical_quotient
  rw [model.slope_formula (by norm_num),erased.slope_formula (by norm_num)] at hh
  have h : ∀ a b, collapse.val a = collapse.val b ↔ (⊤ : Setoid Bool).r a b :=
    fun _ _ => ⟨fun _ => trivial,fun _ => Subsingleton.elim _ _⟩
  exact ⟨⟨⟨1,collapse,⟨he,hv⟩,h⟩,fun _ _ _ _ _ _ => trivial⟩,
    ⟨⟨1,collapse,⟨he,hv,hh⟩,h⟩,fun _ _ _ _ _ _ => trivial⟩⟩

end Critical
end Visibility
