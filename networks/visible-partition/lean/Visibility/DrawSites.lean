module
public import Visibility.CavityError

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Pin
variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} [NeZero n]

theorem expect_cons {X : Type*} [Fintype X] (p : FiniteLaw X) (k : ℕ)
    (f : (Fin (k+1) → X) → ℝ) :
    (FiniteLaw.pi (fun _ : Fin (k+1) => p)).expect f =
      (FiniteLaw.pi (fun _ : Fin k => p)).expect fun z =>
        p.expect fun i => f (Fin.cons (α := fun _ => X) i z) := by
  let e := Fin.consEquiv (n := k) (fun _ => X)
  rw [expect,← e.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [expect,FiniteLaw.pi,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  change (∏ j, p.weight (Fin.cons (α := fun _ => X) i z j)) * f (Fin.cons i z) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

namespace SBM
open Visibility.Star

theorem draw_sites (Q : FiniteLaw (Labels n L)) (k : ℕ)
    {f : Children L k → ℝ} (hf : Continuous f) :
    ∫ v, f v ∂draws (emp Q) k = (positions n k).expect (fun z => f (kids Q z)) := by
  induction k with
  | zero =>
    let v := kids Q (default : Fin 0 → Fin n)
    have he (z : Children L 0) : f z = f v := congrArg f (Subsingleton.elim _ _)
    rw [integral_eq_const (Eventually.of_forall he)]
    simp only [he,expect_const]
  | succ k ih =>
    let g := fun (v : Children L k) (u : Msg L) => f (prepend u v)
    have hc : Continuous (Function.uncurry g) := hf.comp (prepend_cont.comp continuous_swap)
    have hg := continuous_parametric_integral_of_continuous (μ := (emp Q).toMeasure)
      hc isCompact_univ
    simp only [Measure.restrict_univ] at hg
    rw [draws_cons _ _ hf]
    refine (ih hg).trans ?_
    rw [positions,positions,expect_cons]
    refine expect_congr _ fun z => ?_
    have hy : Continuous (g (kids Q z)) := hf.comp
      (prepend_cont.comp (continuous_id.prodMk continuous_const))
    apply (empirical_eval (uniform (Fin n)) (labelsAt n) Q hy).trans
    refine expect_congr _ fun i => congrArg f ?_
    funext j
    refine Fin.cases ?_ (fun d => ?_) j <;> simp [prepend,kids]

end SBM
end Visibility
