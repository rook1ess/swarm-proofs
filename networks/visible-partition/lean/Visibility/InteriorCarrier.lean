module
public import Visibility.InteriorWeight

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)


open MarkFlow
variable [Nonempty L] {T C U : ℝ}
universe v w

theorem uniform_interior (T U : ℝ) (hc : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
      ∀ {Z : Type w} [Fintype Z] (H : Side L Z),
      ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T → ∀ z ∈ Set.Icc (0:ℝ) U,
      ∀ x : M.Domain, a ≤ Star.eval (interiorTest L) (clock M W H ht z x).val := by
  obtain ⟨ρ,hρ,h⟩ := empty_interior M T
  let B := (ρ/exp T/cutoff L C)^(Fintype.card L)/(2*Fintype.card L*C)
  have hB : 0 < B := by
    have := cutoff_pos L hc
    unfold B
    positivity
  refine ⟨exp (-U)*(exp (-T)*ρ*B),by positivity,?_⟩
  intro Y _ W hW Z _ H t ht ht' z hz x
  have he := pulse_interior W H (M.updateLaw ht x.property) hz.1
  apply le_trans _ he
  apply mul_le_mul (exp_le_exp.mpr (neg_le_neg hz.2)) _ (by positivity) (exp_pos _).le
  rw [Star.eval,W.fuse_eval _ (interiorTest L).continuous]
  let v : Children L 0 := Fin.elim0
  have hp (u : Msg L) : 0 ≤ W.test (interiorTest L) u :=
    Finset.sum_nonneg fun i _ => mul_nonneg (W.weight_pos i u).le (interior_nonneg _)
  apply le_trans _ (empty_event M ht x.property v (W.test_cont (interiorTest L).continuous) hp)
  obtain ⟨h₁,h₂⟩ := h t ⟨ht,ht'⟩ v
  exact mul_le_mul
    (mul_le_mul (exp_le_exp.mpr (neg_le_neg ht')) h₁ hρ.le (exp_pos _).le)
    (interior_mark W (by positivity : 0 < ρ/exp T) h₂ hc hW)
    hB.le (mul_nonneg (exp_pos _).le (M.mass_pos _ _).le)

omit [Nonempty L] in
theorem interior_limit {I : Type*} {l : Filter I} [l.NeBot] {x : I → Law L}
    {a : ℝ} (ha : 0 < a) (hl : Tendsto x l (𝓝 μ))
    (hh : ∀ᶠ i in l, a ≤ Star.eval (interiorTest L) (x i)) :
    ∃ u ∈ μ.toMeasure.support, Interior u :=
  interior_point μ (ha.trans_le (ge_of_tendsto ((Star.eval_cont _).continuousAt.tendsto.comp hl) hh))

end Leaf
end Visibility
