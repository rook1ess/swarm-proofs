module

public import Astra.CutSeries
public import Astra.RoundTable

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}
open MeasureTheory

abbrev IntegralRule (L : Type) [Fintype L] := (Msg L → ℝ) → ℝ

def drawFold (Q : IntegralRule L) : (k : ℕ) → (Children L k → ℝ) → ℝ
  | 0, f => f (fun _ => origin L)
  | k+1, f => drawFold Q k (fun v => Q (fun y => f (Fin.cons y v)))

theorem cons_cont {L : Type} [Fintype L] (k : ℕ) :
    Continuous (fun p : Children L k × Msg L => (Fin.cons p.2 p.1 : Children L (k+1))) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa using! (continuous_snd : Continuous (fun p : Children L k × Msg L => p.2))
  | succ i =>
    simp only [Fin.cons_succ]
    exact (continuous_apply i).comp continuous_fst

omit [DecidableEq L] in
theorem drawFold_exact {Q : IntegralRule L} {μ : Law L}
    (hQ : ∀ f, Continuous f → Q f = ∫ x, f x ∂μ.toMeasure)
    (k : ℕ) (f : Children L k → ℝ) (hf : Continuous f) :
    drawFold Q k f = ∫ z, f z ∂draws μ k := by
  induction k with
  | zero =>
    have he : f = fun _ => f (fun _ => origin L) := funext fun z =>
      congrArg f (Subsingleton.elim _ _)
    rw [he,integral_const,probReal_univ,one_smul]
    rfl
  | succ k ih =>
    have hc := hf.comp (cons_cont k)
    have he (v : Children L k) :
        Q (fun y => f (Fin.cons y v)) = ∫ y, f (Fin.cons y v) ∂μ.toMeasure :=
      hQ _ (hc.comp (continuous_const.prodMk continuous_id))
    have hc' : Continuous (Function.uncurry (fun (v : Children L k) (y : Msg L) =>
        f (Fin.cons y v))) := hc
    have ht := continuous_parametric_integral_of_continuous (μ := μ.toMeasure)
      hc' isCompact_univ
    simp only [Measure.restrict_univ] at ht
    rw [draws_cons μ k hf,drawFold]
    simp_rw [he]
    exact ih _ ht

def leafRule (Q : IntegralRule L) (r : ℝ) : IntegralRule L :=
  fun f => (Q f+f (origin L))/(1+r)

def leaf (S : Sym L) (J : ℕ) (Q : IntegralRule L) (r : ℝ) :=
  ∑ k ∈ Finset.range (J+1), pois (1+r) k *
    drawFold (leafRule Q r) k (fun v => Λ (S.norm v))

def Represents (Q : IntegralRule L) (A : Supply L) :=
  ∀ f : Msg L → ℝ, Continuous f → Q f = A.moment f

omit [DecidableEq L] in
theorem leaf_exact (S : Sym L) (J : ℕ) {A : Supply L} {Q : IntegralRule L} (h : Represents Q A) :
    leaf S J Q A.mass = initial S J A := by
  let μ := (input (standard A (le_refl 0)) blank.law).val
  have hh : ∀ f, Continuous f → leafRule Q A.mass f = ∫ u, f u ∂μ.toMeasure := by
    intro f hf
    have he := input_int (standard A (le_refl 0)) blank.law hf
    rw [leafRule,h f hf,div_eq_iff (by linarith [A.nonneg] : 1+A.mass ≠ 0)]
    unfold μ
    linarith only [he]
  unfold leaf initial cutoff
  apply Finset.sum_congr rfl
  intro k _
  rw [drawFold_exact hh,show pois (1+0+A.mass) k = pois (1+A.mass) k by rw [add_zero]]
  · rfl
  exact ((S.norm_cont.mul (S.norm_cont.log fun v => (S.norm_pos v).ne')).sub
    S.norm_cont).add continuous_const

end Astra.Scheme
