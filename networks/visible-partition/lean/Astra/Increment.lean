module

public import Astra.Field

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Supply

namespace Supply
variable {L : Type*} [Fintype L] [Nonempty L] {M t u a : ℝ}
  {A B : Supply L} {h : Fits M t A} {g : Fits M u B}
  {D : Balanced L → Balanced L}

structure Increment (h : Fits M t A) (g : Fits M u B) (a : ℝ) (D : Balanced L → Balanced L)
    : Prop where
  nonneg : 0 ≤ a
  change : ∀ x : Balanced L, ∀ f : Msg L → ℝ, Continuous f →
    M * ((∫ z, f z ∂(input g x).val.toMeasure) - ∫ z, f z ∂(input h x).val.toMeasure) =
      a * ((∫ z, f z ∂(D x).val.toMeasure) - f (origin L))

theorem time_inc (h : Fits M t A) (g : Fits M u A) (hu : t ≤ u) :
    Increment h g (u-t) id := by
  refine ⟨sub_nonneg.mpr hu,?_⟩
  intro x f hf
  rw [mul_sub,input_int h x hf,input_int g x hf,id_eq]
  ring

theorem push_inc (ha : 0 ≤ a) (h : Fits M t A) (z : Balanced L)
    (g : Fits M t (A.push ha z)) : Increment h g a (fun _ => z) := by
  refine ⟨ha,?_⟩
  intro x f hf
  rw [mul_sub,input_int h x hf,input_int g x hf,push_int _ _ _ hf,push_mass]
  ring

theorem Increment.mono (hi : Increment h g a D) (x : Balanced L) :
    Refines (input h x).val (input g x).val := by
  intro f hf
  have hl := Sym.origin_le (D x).property f hf
  change (∫ z, f z ∂Measure.dirac (origin L)) ≤ _ at hl
  rw [integral_dirac] at hl
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ h.pos
  rw [hi.change x f hf.1]
  exact mul_nonneg hi.nonneg (sub_nonneg.mpr hl)

end Supply

namespace Sym
variable {L : Type*} [Fintype L] [Nonempty L] (S : Sym L)
  {M t u a : ℝ} {A B : Supply L} {h : Fits M t A} {g : Fits M u B}
  {D : Balanced L → Balanced L}

omit [Nonempty L] in
theorem probe_flat [Nonempty L] (ν : Law L) : S.probe ν (origin L) = 0 := by
  simp only [probe,S.link_comm (origin L),link_origin,Λ_one,integral_zero]

theorem field_compare (hi : Increment h g a D) : (S.field h).Before (S.field g) :=
  fun x => S.bp_mono h.pos.le (input h x).property (input g x).property (hi.mono x)

theorem test_change (hi : Increment h g a D) (x : Balanced L) (ν : Law L) :
    M*(S.coupling ν (input g x).val - S.coupling ν (input h x).val) =
      a*S.coupling ν (D x).val := by
  have he := hi.change x _ (S.probe_cont ν)
  rw [S.probe_flat,sub_zero] at he
  rw [S.coupling_comm ν,S.coupling_comm ν,S.coupling_comm ν]
  exact he

variable [DecidableEq L]

theorem choice_order (hi : Increment h g a D) :
    Refines (S.choice h).val (S.choice g).val :=
  (S.field h).select_mono (S.field g) (S.field_compare hi)

theorem field_secant (hi : Increment h g a D) :
    a*S.coupling (S.choice h).val (D (S.choice h)).val -
      (u-t)/2*S.coupling (S.choice h).val (S.choice h).val ≤ S.enrichedF g - S.enrichedF h ∧
    S.enrichedF g - S.enrichedF h ≤ a*S.coupling (S.choice g).val (D (S.choice g)).val -
      (u-t)/2*S.coupling (S.choice g).val (S.choice g).val := by
  have ht (p : Balanced L) : (S.field h).site p = S.ψ M (input h p).val := rfl
  have hu (p : Balanced L) : (S.field g).site p = S.ψ M (input g p).val := rfl
  constructor
  · let x := S.choice h
    have ho := S.field_compare hi x
    have hf : (S.field h).T x = x := S.choice_fixed _
    rw [hf] at ho
    have hv : (S.field g).potential x ≤ S.enrichedF g :=
      (S.field g).ordered_best x (Or.inl ho)
    have he := S.ψ_support h.pos.le (input h x).property (input g x).property (Or.inl (hi.mono x))
    rw [S.test_change hi x] at he
    have hb : S.bpLaw h.pos.le (input h x).property = x.val := congrArg Subtype.val hf
    rw [hb] at he
    rw [S.value_choice h,Engine.potential,ht]
    rw [Engine.potential,hu] at hv
    dsimp [x] at he hv
    linarith
  · let x := S.choice g
    have ho := S.field_compare hi x
    have hf : (S.field g).T x = x := S.choice_fixed _
    rw [hf] at ho
    have hv : (S.field h).potential x ≤ S.enrichedF h :=
      (S.field h).ordered_best x (Or.inr ho)
    have he := S.ψ_support h.pos.le (input g x).property (input h x).property (Or.inr (hi.mono x))
    rw [← neg_sub, mul_neg,S.test_change hi x] at he
    have hb : S.bpLaw g.pos.le (input g x).property = x.val := congrArg Subtype.val hf
    rw [hb] at he
    rw [S.value_choice g,Engine.potential,hu]
    rw [Engine.potential,ht] at hv
    dsimp [x] at he hv
    linarith

end Sym
end Astra
