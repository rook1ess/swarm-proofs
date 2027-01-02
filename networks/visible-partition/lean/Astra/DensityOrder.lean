module

public import Astra.BitStack
public import Astra.BoundaryCurve

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}
open FiniteLaw Binary

def normalized := S.threshold*S.r^2

theorem normalized_pos : 0 < S.normalized := mul_pos S.threshold_pos (pow_pos S.hr.1 2)

def upperFactor := 1+8*(S.r*qreal L)
def lowerFactor := 1-8*(S.r*qreal L)

omit [DecidableEq L] in
theorem upperFactor_pos : 0 < S.upperFactor := by
  have hq := qpos L
  have := S.hr.1
  unfold upperFactor; positivity

theorem edgeBit_le (T : Sym L) (hs : S.r ≤ 1/2) (hr : T.r ≤ 1/2)
    (h : S.upperFactor*(t*S.r^2) ≤ T.lowerFactor*(u*T.r^2))
    {n : ℕ} (s : Small (t/n) S.upper) (r : Small (u/n) T.upper)
    (hs' : t/n ≤ S.r*qreal L) (hr' : u/n ≤ T.r*qreal L) (e : Edge n)
    (p : FiniteLaw (Labels n L)) : (S.edgeBit s e).cost p ≤ (T.edgeBit r e).cost p := by
  have ha := (S.edgeBit_range s e p hs hs').2
  have hb := (T.edgeBit_range r e p hr hr').1
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (Nat.cast_nonneg n))
    (sq_nonneg (pair p e.val.1 e.val.2))
  unfold upperFactor lowerFactor at hh
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  refine ha.trans (le_trans ?_ hb)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

/-- Comparison at two signal strengths, before taking the graph limit. -/
theorem dense_graph_order (T : Sym L) (hs : S.r ≤ 1/2) (hr : T.r ≤ 1/2)
    (ht : 0 < t) (hu : 0 < u)
    (h : S.upperFactor*(t*S.r^2) ≤ T.lowerFactor*(u*T.r^2)) :
    ∀ᶠ k : ℕ in atTop, S.D (k+1) t ≤ T.D (k+1) u := by
  filter_upwards [S.regular_eventually t,T.regular_eventually u,
    (tendsto_size.const_div_atTop t).eventually_le_const (mul_pos S.hr.1 (qpos L)),
    (tendsto_size.const_div_atTop u).eventually_le_const (mul_pos T.hr.1 (qpos L))]
    with k hk hl hd he
  let n := k+1
  have s := S.small ht hk
  have r := T.small hu hl
  have hh := Signal.stack_le (S.edgeBit s (n := n)) (T.edgeBit r)
    (S.edgeBit_le T hs hr h s r hd he) (S.model.iid n)
  have hg : (S.graphSignal s).cost (S.model.iid n) ≤ (T.graphSignal r).cost (T.model.iid n) := by
    unfold graphSignal
    rw [stack_signal,stack_signal]
    exact hh
  have hh' := div_le_div_of_nonneg_right hg (Nat.cast_nonneg n)
  rw [graph_cost,graph_cost] at hh'
  exact hh'

theorem dense_value_order (T : Sym L) (hs : S.r ≤ 1/2) (hr : T.r ≤ 1/2)
    (ht : 0 < t) (hu : 0 < u)
    (h : S.upperFactor*(t*S.r^2) ≤ T.lowerFactor*(u*T.r^2)) :
    S.F t ≤ T.F u :=
  le_of_tendsto_of_tendsto (S.graph_limit_succ ht.le) (T.graph_limit_succ hu.le)
    (S.dense_graph_order T hs hr ht hu h)

theorem normalized_order (T : Sym L) (hs : S.r ≤ 1/2) (hr : T.r ≤ 1/2)
    (hl : 0 < T.lowerFactor) :
    T.lowerFactor*T.normalized ≤ S.upperFactor*S.normalized := by
  let t := T.lowerFactor*T.normalized/(S.upperFactor*S.r^2)
  have hp := mul_pos S.upperFactor_pos (pow_pos S.hr.1 2)
  have ht := div_pos (mul_pos hl T.normalized_pos) hp
  have he : S.upperFactor*(t*S.r^2) = T.lowerFactor*T.normalized := by
    rw [mul_comm t,← mul_assoc]
    exact mul_div_cancel₀ _ hp.ne'
  have hh := S.dense_value_order T hs hr ht T.threshold_pos he.le
  rw [T.at_threshold] at hh
  have hu := le_of_not_gt (fun h => hh.not_gt ((S.positive_iff ht).mpr h))
  exact he.ge.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
    S.upperFactor_pos.le)

end Astra.Sym
