module
public import Visibility.ChildAction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)

variable {K : M.Domain → M.Domain} {V : M.Domain → ℝ} {x y : M.Domain}


def onLine (x y : M.Domain) (s : ℝ) : M.Domain :=
  ⟨_,chord_prior M x.property y.property s⟩

theorem line_cont (x y : M.Domain) : Continuous (onLine M x y) :=
  (chord_cont x.val y.val).subtype_mk _

theorem line_start (x y : M.Domain) : onLine M x y 0 = x := Subtype.ext (chord_start _ _)

theorem line_finish (x y : M.Domain) : onLine M x y 1 = y := Subtype.ext (chord_finish _ _)

def trace (K : M.Domain → M.Domain) (x y : M.Domain) (s : ℝ) :=
  (K (onLine M x y s)).val

theorem trace_cont (hc : Continuous K) (x y : M.Domain) : Continuous (trace M K x y) :=
  continuous_subtype_val.comp (hc.comp (line_cont M x y))

def integralTest (K : M.Domain → M.Domain) (x y : M.Domain) (f : C(Msg L,ℝ)) :=
  ∫ s, Star.eval f (trace M K x y s) ∂interval

theorem trace_family (hc : Continuous K) (x y : M.Domain) :
    WeakFamily interval (trace M K x y) := by
  intro f
  exact Integrable.of_bound ((Star.eval_cont f).comp
    (trace_cont M hc x y)).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs];exact eval_absolute _ _)

def meanLaw (hc : Continuous K) (x y : M.Domain) : Law L :=
  (trace_family M hc x y).mean

theorem mean_law_prior (hc : Continuous K) (x y : M.Domain) : M.HasPrior (meanLaw M hc x y) :=
  (trace_family M hc x y).prior M fun _ => (K _).property

theorem mean_law_eval (hc : Continuous K) (x y : M.Domain) (f : C(Msg L,ℝ)) :
    Star.eval f (meanLaw M hc x y) = integralTest M K x y f :=
  WeakFamily.eval _ _

structure Rule (t : ℝ) (K : M.Domain → M.Domain) (V : M.Domain → ℝ) : Prop where
  cont : Continuous K
  site : ∀ x y : M.Domain, V y-V x =
    t*(integralTest M K x y (probeGap M x.val y.val)-(M.H y.val-M.H x.val))
  child : ∀ (x y : M.Domain) (f : C(Msg L,ℝ)),
    gap (K y).val (K x).val f = t*integralTest M K x y (childDiff M x.val y.val f)

theorem finite_rule (ht : 0 ≤ t) :
    Rule M t (W.operator M ht) (fun x => W.potential M t x.val) := by
  refine ⟨W.operator_cont M ht,?_,?_⟩
  · intro x y
    rw [Side.potential,Side.potential]
    have he := site_chord M W ht x.property y.property
    rw [middle_eval] at he
    change _ = t*integralTest M (W.operator M ht) x y (probeGap M x.val y.val) at he
    linarith only [he]
  intro x y f
  have he := bp_chord M W ht x.property y.property f
  rw [middle_eval] at he
  exact he

end Leaf
end Visibility
