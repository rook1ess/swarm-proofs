module

public import Astra.Supply

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Supply

namespace Supply
variable {L : Type*} [Fintype L] [Nonempty L] {M t : ℝ}
  {A : Supply L} (h : Fits M t A)

theorem contrast (x y : Balanced L) {f : Msg L → ℝ} (hf : Continuous f) :
    M*((∫ u, f u ∂(input h y).val.toMeasure) - ∫ u, f u ∂(input h x).val.toMeasure) =
      t*((∫ u, f u ∂y.val.toMeasure) - ∫ u, f u ∂x.val.toMeasure) := by
  rw [mul_sub,input_int h y hf,input_int h x hf]; ring

theorem blank_dilution (h : Fits M t (blank (L := L))) (x : Balanced L) :
    Dilution t M x.val (input h x).val := by
  intro f hf
  rw [input_int h x hf, moment]
  simp [blank]

end Supply

namespace Sym
variable {L : Type*} [Fintype L] [Nonempty L] (S : Sym L)
  {M t : ℝ} {A : Supply L} (h : Fits M t A)

theorem coupled_contrast (x y : Balanced L) (ν : Law L) :
    M * (S.coupling ν (input h y).val - S.coupling ν (input h x).val) =
      t * (S.coupling ν y.val - S.coupling ν x.val) := by
  rw [S.coupling_comm ν,S.coupling_comm ν,S.coupling_comm ν,S.coupling_comm ν]
  exact contrast h x y (S.probe_cont ν)

def field : Engine S t where
  nonneg := h.time
  T x := S.iterateBP h.pos.le (input h x)
  site x := S.ψ M (input h x).val
  T_cont := (S.bp_continuous h.pos.le).comp (input_cont h)
  site_cont := (S.ψ_continuous h.pos.le).comp (input_cont h)
  mono {x y} hxy :=
    S.bp_mono h.pos.le (input h x).property (input h y).property (input_mono h hxy)
  support x y ho := by
    have he := S.ψ_support h.pos.le (input h x).property (input h y).property
      (ho.imp (input_mono h) (input_mono h))
    rwa [S.coupled_contrast h x y] at he

theorem empty_T (h : Fits M t (blank (L := L))) (x : Balanced L) :
    (S.field h).T x = S.iterateBP h.time x := by
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  exact (S.delete_idle h.time h.pos.le x.property (input h x).property
    (blank_dilution h x)).2.symm

theorem empty_potential (h : Fits M t (blank (L := L))) (x : Balanced L) :
    (S.field h).potential x = S.Φ t x.val := by
  have he := (S.delete_idle h.time h.pos.le x.property (input h x).property
    (blank_dilution h x)).1
  unfold Φ
  rw [he]; rfl

variable [DecidableEq L]

def choice := (S.field h).select
def enrichedF := (S.field h).value

theorem choice_fixed : (S.field h).T (S.choice h) = S.choice h := (S.field h).select_fixed

theorem value_choice : S.enrichedF h = (S.field h).potential (S.choice h) := rfl

theorem empty_value [Nontrivial L] (h : Fits M t (blank (L := L))) : S.enrichedF h = S.F t := by
  have hf := S.choice_fixed h
  rw [S.empty_T h] at hf
  refine le_antisymm ?_ ?_
  · rw [value_choice,empty_potential]
    exact S.fixed_le h.time ((S.iter_eq_iff h.time _).mp hf)
  obtain ⟨μ,hm,he⟩ := S.attained h.time
  let x : Balanced L := ⟨μ,hm.1⟩
  have hx : (S.field h).T x = x := by rw [S.empty_T]; exact (S.iter_eq_iff h.time _).mpr hm
  rw [← he]
  exact (S.empty_potential h x).ge.trans ((S.field h).best hx)

theorem zero_value (h : Fits M 0 A) (x : Balanced L) :
    S.enrichedF h = S.ψ M (input h x).val := by
  have he : input h (S.choice h) = input h x := by
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    apply mul_left_cancel₀ h.pos.ne'
    rw [input_int h _ f.continuous,input_int h _ f.continuous,zero_mul,zero_mul]
  rw [value_choice,Engine.potential,zero_div,zero_mul,sub_zero]
  change S.ψ M (input h (S.choice h)).val = _
  rw [he]

end Sym
end Astra
