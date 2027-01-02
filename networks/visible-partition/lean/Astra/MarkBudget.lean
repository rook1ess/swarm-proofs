module

public import Astra.DeltaVariance
public import Astra.NoiseWindow

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Direction Signal Binary

namespace Signal
variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]
    {K : Signal X Y} {N : Signal X Z} (A : Signal X V) (p : FiniteLaw X)

theorem span_dominate (hg : Garbled K.send N.send) (k : ℕ) :
    p.after A.send (N.span (K.copies k)) ≤ A.future p N (k+2) - p.after A.send N.cost := by
  rw [future,after_both]
  unfold span
  rw [after_sub]
  apply sub_le_sub _ le_rfl
  apply p.after_mono
  intro q
  rw [copies_after]
  apply q.after_mono
  intro r
  rw [copies_after,after_comm r (K.copies k).send]
  exact r.after_mono _ fun s => copies_garble s hg N.cost_support k

end Signal

variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype Y] [Fintype Z]
    (S : Sym L) {n : ℕ} [NeZero n] (B : Signal (Labels n L) Y)

/-- Any finite family formed by appending marks has this invariant. -/
structure MarkBudget (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  rows : B.ExpRow (m*(S.rowCost/n))
  soft : ∀ {V : Type} [Fintype V] (J : Signal (Labels n L) V),
    (noisy S n).Soft B J (m*S.markVar)

namespace MarkBudget
variable {S B} {m : ℝ}

theorem empty : MarkBudget S (Signal.empty (Labels n L)) 0 := by
  refine ⟨le_rfl,by rw [zero_mul]; exact expRow_empty,?_⟩
  intro V _ J
  rw [zero_mul]; exact soft_empty _ _

theorem marks (D : Direction L Z) (k : ℕ) :
    MarkBudget S ((D.mark S n).copies k) k :=
  ⟨Nat.cast_nonneg _,(D.mark_row S n).copies k,fun {_} _ J => (S.direction_soft J D).copies k⟩

theorem both {Q : Signal (Labels n L) Z} {m' : ℝ} (h : MarkBudget S B m)
    (h' : MarkBudget S Q m') : MarkBudget S (B.both Q) (m+m') := by
  refine ⟨add_nonneg h.nonneg h'.nonneg,by rw [add_mul]; exact h.rows.both h'.rows,?_⟩
  intro V _ J
  rw [add_mul]; exact (h.soft J).both (h'.soft J)

theorem mark (D : Direction L Z) : MarkBudget S (D.mark S n) 1 :=
  ⟨one_pos.le,by rw [one_mul]; exact D.mark_row S n,by
    intro V _ J
    rw [one_mul]; exact S.direction_soft J D⟩

end MarkBudget

namespace Sym
variable {Z : Type} [Fintype Z] {t m : ℝ} (s : Small (t/n) S.upper)

def sensitivityCap (n : ℕ) (t m : ℝ) (k : ℕ) (d : ℝ) :=
  Real.exp (m*(S.rowCost/n)+4*t*S.rowCost+S.rowCost/n+k*(S.rowCost/n)) *
    ((m*S.markVar+n*S.edgeVar t*(24*S.shiftCost))*d + S.markVar*(4*S.upper^2)+k*(2*S.width)^2)

theorem increment_variance (h : MarkBudget S B m) (D : Direction L Z) (k : ℕ) :
    let A := S.data B s
    let K := A.both (noisy S n)
    let J := (D.mark S n).copies k
    let P := S.model.iid n
    (P.output (K.both J).send).covariance (K.changeLog J P) (K.changeLog J P) ≤
      S.sensitivityCap n t m k (S.gainNoise A (k+2)) := by
  intro A K J P
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : 0 < t := (div_pos_iff_of_pos_right hn).mp s.pos
  have hm := h.nonneg
  have hw := S.rowCost_pos
  have hv := S.markVar_pos
  have hh := s.hpos
  have hc := S.shiftCost_pos
  apply (S.delta_variance A D k (show 0 ≤ m*(S.rowCost/n)+4*t*S.rowCost by positivity) (h.rows.both (S.graph_row s))
    ((h.soft J).both (S.soft_graph s J))).trans
  have hg := Signal.span_dominate A P (D.mark_garbled S n) k
  unfold sensitivityCap gainNoise
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg (show 0 ≤ m*S.markVar+n*S.edgeVar t*(24*S.shiftCost) by unfold edgeVar; positivity))
    le_rfl) le_rfl

end Sym
end Astra
