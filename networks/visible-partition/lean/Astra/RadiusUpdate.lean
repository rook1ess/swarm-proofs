module

public import Astra.UpdateSquare

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Equiv

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

def radFn (L : Type*) [Fintype L] [Nontrivial L] : C(Msg L,ℝ) :=
  ⟨radius,radius_cont⟩

namespace Sym
variable (S : Sym L)

def fieldSignal (μ : Law L) := S.r^2*sqSignal μ

omit [DecidableEq L] in
theorem fieldSignal_nonneg (μ : Law L) : 0 ≤ S.fieldSignal μ :=
  mul_nonneg (sq_nonneg _) (signal_nonneg μ)

theorem update_radius (hq : 5 ≤ qreal L) (h : Invariant μ) (hm : Centered μ) (x : Msg L) :
    S.transfer μ (radFn L) x ≤ (1+7*qreal L*S.fieldSignal μ)*radius x +
      (qreal L-1)*S.fieldSignal μ := by
  have hh (y : Msg L) : S.advanceTest (radFn L) x y ≤
      qreal L*(S.squareMass x y+S.offTotal x y-(S.link x y-1))-S.link x y := by
    change S.link x y * radius (S.revise x y) ≤ _
    rw [radius_eq]
    linarith only [mul_le_mul_of_nonneg_left (S.update_square x y) (qpos L).le]
  have hl := compact_int (μ := μ.toMeasure) (S.link_cont_right x)
  have ha : Integrable (fun y => S.squareMass x y + S.offTotal x y) μ.toMeasure :=
    (compact_int (S.squareMass_cont x)).add (compact_int (S.offTotal_cont x))
  have hb : Integrable (fun y => S.link x y-1) μ.toMeasure := hl.sub (integrable_const _)
  have hi : Integrable (fun y => qreal L*(S.squareMass x y+S.offTotal x y-(S.link x y-1)))
      μ.toMeasure := (ha.sub hb).const_mul _
  apply (integral_mono (compact_int (S.advanceTest_right _ x)) (hi.sub hl) hh).trans
  change (∫ y, qreal L*(S.squareMass x y+S.offTotal x y-(S.link x y-1))-S.link x y
    ∂μ.toMeasure) ≤ _
  rw [integral_sub hi hl,integral_const_mul,integral_sub ha hb,
    integral_add (compact_int (S.squareMass_cont x)) (compact_int (S.offTotal_cont x)),
    integral_sub hl (integrable_const _),S.squareMass_mean h hm,S.link_mean hm,
    integral_const,probReal_univ,one_smul]
  have hu := mul_le_mul_of_nonneg_left (S.offTotal_mean hq h hm x) (qpos L).le
  have he := mul_nonneg (S.fieldSignal_nonneg μ) (radius_pos x)
  unfold fieldSignal at he ⊢
  rw [radius_eq] at hu he ⊢
  linarith only [hu,he]

omit [DecidableEq L] in
theorem response_upper {f : C(Msg L,ℝ)} {a b : ℝ} (hm : Centered μ)
    (hf : ∀ x, S.transfer μ f x ≤ a*f x+b) (k : ℕ) :
    S.response μ f (k+1) ≤ a*S.response μ f k+b := by
  rw [response_succ]
  have he (z : Children L k) : S.tested (S.transfer μ f) z ≤ a*S.tested f z+b*S.norm z := by
    unfold tested
    linarith only [mul_le_mul_of_nonneg_left (hf (S.root z)) (S.norm_pos z).le]
  have h₁ : Integrable (fun z => a*S.tested f z) (draws μ k) :=
    (compact_int (S.tested_cont f.continuous)).const_mul _
  have h₂ : Integrable (fun z => b*S.norm z) (draws μ k) :=
    (compact_int S.norm_cont).const_mul _
  unfold response
  have hb : b = b*(∫ z, S.norm z ∂draws μ k) := by rw [S.norm_mean hm,mul_one]
  rw [hb,← integral_const_mul,← integral_const_mul,
    ← integral_add h₁ h₂]
  exact integral_mono (compact_int (S.tested_cont (S.transfer μ f).continuous)) (h₁.add h₂) he

end Sym
end Astra
