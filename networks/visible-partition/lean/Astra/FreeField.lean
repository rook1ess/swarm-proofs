module

public import Astra.SeparatingMark
public import Astra.Initial

@[expose] public section
noncomputable section
namespace Astra
open Supply MeasureTheory

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L]

namespace Supply
variable {A B : Supply L} {t M N : ℝ}

omit [DecidableEq L] [Nontrivial L] in
theorem standard (A : Supply L) {t : ℝ} (ht : 0 ≤ t) : Fits (1+t+A.mass) t A :=
  ⟨by linarith [A.nonneg], ht, by linarith⟩

omit [DecidableEq L] in
theorem capacity (h : Fits M t A) (g : Fits N t B)
    (he : A.mass = B.mass) (hi : ∀ f : Msg L → ℝ, Continuous f → A.moment f = B.moment f)
    (x : Balanced L) : Dilution M N (input h x).val (input g x).val := by
  intro f hf
  rw [input_int h x hf,input_int g x hf,he,hi _ hf]
  ring

end Supply

namespace Sym
variable (S : Sym L) {t M N : ℝ} {A B : Supply L}

omit [DecidableEq L] in
theorem field_eq (h : Fits M t A) (g : Fits N t B)
    (he : A.mass = B.mass) (hi : ∀ f : Msg L → ℝ, Continuous f → A.moment f = B.moment f) :
    S.field h = S.field g := by
  have hd (x : Balanced L) := S.delete_idle h.pos.le g.pos.le
    (input h x).property (input g x).property (capacity h g he hi x)
  have ht : (S.field h).T = (S.field g).T :=
    funext fun x => Subtype.ext (ProbabilityMeasure.toMeasure_injective (hd x).2)
  have hs : (S.field h).site = (S.field g).site := funext fun x => (hd x).1
  generalize S.field h = P at *
  generalize S.field g = Q at *
  cases P; cases Q; congr

def experiment (t : ℝ) (A : Supply L) : Engine S (max 0 t) :=
  S.field (standard A (le_max_left 0 t))

def free (t : ℝ) (A : Supply L) := (S.experiment t A).value
def star (t : ℝ) (A : Supply L) := (S.experiment t A).select

theorem free_eq (h : Fits M t A) : S.free t A = S.enrichedF h := by
  have he : (⟨max 0 t,le_max_left _ _⟩ : Set.Ici (0:ℝ)) = ⟨t,h.time⟩ :=
    Subtype.ext (max_eq_right h.time)
  refine (congrArg (fun z : Set.Ici (0:ℝ) => S.enrichedF (standard A z.property)) he).trans ?_
  exact congrArg Engine.value (S.field_eq (standard A h.time) h rfl (fun _ _ => rfl))

theorem star_eq (h : Fits M t A) : S.star t A = S.choice h := by
  have he : (⟨max 0 t,le_max_left _ _⟩ : Set.Ici (0:ℝ)) = ⟨t,h.time⟩ :=
    Subtype.ext (max_eq_right h.time)
  refine (congrArg (fun z : Set.Ici (0:ℝ) => S.choice (standard A z.property)) he).trans ?_
  exact congrArg Engine.select (S.field_eq (standard A h.time) h rfl (fun _ _ => rfl))

theorem free_congr (t : ℝ) (he : A.mass = B.mass)
    (hi : ∀ f : Msg L → ℝ, Continuous f → A.moment f = B.moment f) : S.free t A = S.free t B :=
  congrArg Engine.value (S.field_eq _ _ he hi)

theorem free_empty (ht : 0 ≤ t) : S.free t blank = S.F t :=
  (S.free_eq (standard blank ht)).trans (S.empty_value _)

theorem free_start (A : Supply L) : S.free 0 A = S.ψ (1+0+A.mass)
    (input (standard A (le_refl 0)) blank.law).val :=
  (S.free_eq (standard A (le_refl 0))).trans (S.zero_value _ _)

end Sym
end Astra
