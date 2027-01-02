module

public import Astra.RawError

@[expose] public section
noncomputable section
namespace Astra.Supply
open FiniteLaw MeasureTheory

variable {L : Type} [Fintype L] [Nontrivial L] {M t : ℝ} {A : Supply L} (h : Fits M t A)

def splitLaw (h : Fits M t A) : FiniteLaw (Fin 3) where
  weight := ![t/M,A.mass/M,(M-(A.mass+t))/M]
  nonneg i := by
    fin_cases i
    · exact div_nonneg h.time h.pos.le
    · exact div_nonneg A.nonneg h.pos.le
    · exact div_nonneg (by linarith [h.cap]) h.pos.le
  total := by
    simp [Fin.sum_univ_succ]
    have := h.pos
    field_simp
    ring

def raw (h : Fits M t A) (μ : Law L) : Law L :=
  lawMean (splitLaw h) ![μ,A.law.val,trivialLaw L]

theorem raw_int (μ : Law L) {f : Msg L → ℝ} (hf : Continuous f) :
    M * (∫ u, f u ∂(raw h μ).toMeasure) =
      A.moment f + t*(∫ u, f u ∂μ.toMeasure) + (M-(A.mass+t))*f (origin L) := by
  rw [raw,lawMean_int _ _ hf]
  have he : ∫ u, f u ∂(trivialLaw L).toMeasure = f (origin L) := integral_dirac f _
  simp [expect,splitLaw,Fin.sum_univ_succ,he,moment]
  have := h.pos
  field_simp
  ring

theorem raw_eq (x : Balanced L) : raw h x.val = (input h x).val := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply mul_left_cancel₀ h.pos.ne'
  rw [raw_int _ _ f.continuous,input_int _ _ f.continuous]

theorem raw_difference (μ ν : Law L) {f : Msg L → ℝ} (hf : Continuous f) :
    M*gapEval (raw h μ) (raw h ν) f = t*gapEval μ ν f := by
  rw [gapEval,mul_sub,raw_int _ _ hf,raw_int _ _ hf,gapEval]
  ring

theorem raw_common : CommonInput (raw h) := by
  intro μ ν f hf
  apply le_of_mul_le_mul_left _ h.pos
  have he := congrArg abs (raw_difference h μ ν hf)
  rw [abs_mul,abs_mul,abs_of_pos h.pos,abs_of_nonneg h.time] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith [h.cap,A.nonneg]) (abs_nonneg _)

variable {n : ℕ}

def listLaw (v : Children L n) : Law L :=
  if hn : n = 0 then trivialLaw L else
    letI : NeZero n := ⟨hn⟩
    (uniform (Fin n)).atoms v

theorem listLaw_int (v : Children L n) (g : Msg L → ℝ) :
    (n:ℝ)*(∫ u, g u ∂(listLaw v).toMeasure) = ∑ i, g (v i) := by
  by_cases hn : n = 0
  · subst n; simp
  · let : NeZero n := ⟨hn⟩
    simp only [listLaw,dite_eq_right hn,atoms_int,expect_uniform,Fintype.card_fin]
    exact mul_div_cancel₀ _ (by exact_mod_cast hn)

variable {a : ℝ}

theorem slots_int (v : Children L n) (h : Fits M (n*a) A)
    {f : Msg L → ℝ} (hf : Continuous f) :
    M * (∫ u, f u ∂(raw h (listLaw v)).toMeasure) =
      A.moment f + a*(∑ i, f (v i)) + (M-(A.mass+n*a))*f (origin L) := by
  rw [raw_int _ _ hf,← listLaw_int v f]
  ring

end Astra.Supply
