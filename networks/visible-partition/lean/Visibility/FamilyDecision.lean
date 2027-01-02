module
public import Visibility.BaireDecision
public import Visibility.ModelSpace

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

universe u
abbrev Parameter (Y : Type*) := ∀ (L : Type u) [Fintype L], SBM L → ℝ → Y

/-- The arbitrary determining map has no regularity requirement. -/
def DeterminesIntegers {Y : Type*} (T : Parameter.{u} Y) :=
  ∀ F : Parameter.{u} ℤ, Estimable F →
    ∃ g : Y → ℤ, ∀ (L : Type u) [Fintype L] (M : SBM L) (t : ℝ), 0 < t →
      F L M t = g (T L M t)

namespace NoFinest
variable {L C : Type u} [Fintype L] [Fintype C] {Θ Y : Type*} [TopologicalSpace Θ]

theorem continuous_graph (n : ℕ) (t : ℝ) (A : Graph n → Prop) :
    Continuous (fun M : SBM L => prob (M.law n t) A) := by
  unfold prob
  simp only [Model.law,output_expect]
  simp only [expect,Model.iid,Model.channel,FiniteLaw.pi]
  refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun i _ => SBM.prior_cont (x i)
  refine continuous_finsetSum _ fun g _ => Continuous.mul ?_ continuous_const
  apply continuous_finsetProd
  intro e _
  have hh : Continuous (fun M : SBM L => clip (M.rate t x e)) :=
    continuous_const.max ((continuous_const.mul (SBM.kernel_cont (x e.val.1) (x e.val.2))).div_const _ |>.min
      continuous_const)
  cases g e
  · simp only [coin,Bool.false_eq_true,↓reduceIte]
    exact continuous_const.sub hh
  · simp only [coin,↓reduceIte]
    exact hh

theorem continuous_laws {M : Θ → SBM L} (h : Continuous M) (t : ℝ) :
    ContinuousExperiment (fun θ => observe (M θ) t) :=
  fun n A => (continuous_graph n t A).comp h

variable [Nonempty Θ] [BaireSpace Θ] [MetricSpace Y]
    {M : Θ → SBM L} {Q : SBM C} {T : Parameter.{u} Y} {ε : ℝ}

theorem coincides (hc : Continuous M) (hε : 0 < ε)
    (h : ¬ UniformDetection (fun θ => observe (M θ) 1) (observe Q 1) ε)
    (ht : Estimable T) : ∃ θ, T L (M θ) 1 = T C Q 1 := by
  obtain ⟨S,hS⟩ := ht
  by_contra! he
  exact h (uniform_separation (continuous_laws hc 1) (hS C Q 1 zero_lt_one)
    (fun θ => hS L (M θ) 1 zero_lt_one) he hε)

theorem no_finest_of_family (hc : Continuous M) (hε : 0 < ε)
    (h : ¬ UniformDetection (fun θ => observe (M θ) 1) (observe Q 1) ε)
    (hf : ∀ θ, ∃ F : Parameter.{u} ℤ, Estimable F ∧ F L (M θ) 1 ≠ F C Q 1)
    (ht : Estimable T) : ¬ DeterminesIntegers T := by
  intro hall
  obtain ⟨θ,he⟩ := coincides hc hε h ht
  obtain ⟨F,hF,hne⟩ := hf θ
  obtain ⟨g,hg⟩ := hall F hF
  exact hne ((hg L (M θ) 1 zero_lt_one).trans
    ((congrArg g he).trans (hg C Q 1 zero_lt_one).symm))

end NoFinest
end Visibility
