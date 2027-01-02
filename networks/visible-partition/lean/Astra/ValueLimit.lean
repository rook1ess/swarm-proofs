module

public import Astra.RuleLimit

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L]
    {α : Type} {l : Filter α} {X : α → Sym L} {S : Sym L}
    {M H : ℕ} {Q : IntegralRule L}

variable (hx : Tendsto (fun a => (X a).r) l (𝓝 S.r))
include hx

theorem game_limit (h : StableRule l Q) (M H n J k : ℕ) (r : ℝ) :
    Tendsto (fun a => finiteGame (X a) M H n J k Q r) l (𝓝 (finiteGame S M H n J k Q r)) := by
  induction k generalizing Q r with
  | zero =>
    simp only [finiteGame]
    exact tendsto_const_nhds.mul (leaf_limit hx h J r)
  | succ k ih =>
    simp only [finiteGame]
    apply Tendsto.finset_inf'_nhds_apply
    intro i _
    apply Tendsto.finset_sup'_nhds_apply
    intro j _
    exact (ih (extra_stable n h j) _).add
      (((interaction_limit hx i i).div_const _).sub (interaction_limit hx i j))

theorem eval_limit (M : ℕ) [NeZero M] (t : ℝ) :
    Tendsto (fun a => evaluate (X a) M t) l (𝓝 (evaluate S M t)) :=
  (game_limit hx zero_stable M (denominator L M) (M^2) M (steps (M^2) t) 0).div_const _

omit [DecidableEq L] in
theorem error_limit (T : ℝ) :
    Tendsto (fun a => errorConst (X a) T) l (𝓝 (errorConst S T)) := by
  have hu : Tendsto (fun a => (X a).upper) l (𝓝 S.upper) :=
    tendsto_const_nhds.add (hx.mul_const _)
  have hl : Tendsto (fun a => (X a).lower) l (𝓝 S.lower) :=
    tendsto_const_nhds.sub hx
  have hw : Tendsto (fun a => (X a).width) l (𝓝 S.width) :=
    (tendsto_const_nhds.div hl S.lower_pos.ne').add (hu.const_mul _)
  have hb : Tendsto (fun a => (X a).markBound) l (𝓝 S.markBound) := (hu.pow 2).const_mul _
  have ha : Tendsto (fun a => netConst (X a)) l (𝓝 (netConst S)) :=
    ((hw.mul (hx.mul_const _)).mul_const _).add (hb.const_mul _)
  exact ((hb.const_mul _).add (((ha.const_mul _).add (hb.const_mul _)).const_mul _)).add
    ((hu.log (zero_lt_one.trans_le S.upper_ge).ne').const_mul _)

theorem value_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun a => (X a).F t) l (𝓝 (S.F t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
    (errorConst S t+1)).eventually_lt_const (show 0 < ε/3 by positivity)
  obtain ⟨m,hm,hm'⟩ := (he.and (eventually_gt_atTop 0)).exists
  let : NeZero m := ⟨hm'.ne'⟩
  have hi := (error_limit hx t).eventually_lt_const (show errorConst S t < errorConst S t+1 by linarith)
  have hj := (Metric.tendsto_nhds.mp (eval_limit hx m t)) (ε/3) (by positivity)
  filter_upwards [hi,hj] with a ha hb
  rw [Real.dist_eq] at hb ⊢
  have hu := (evaluate_error (X a) m ht le_rfl).trans
    (div_le_div_of_nonneg_right ha.le (Nat.cast_nonneg _))
  have hv := (evaluate_error S m ht le_rfl).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
  have hd := abs_sub_le ((X a).F t) (evaluate (X a) m t) (S.F t)
  have hs := abs_sub_le (evaluate (X a) m t) (evaluate S m t) (S.F t)
  rw [abs_sub_comm (evaluate S m t) (S.F t)] at hs
  linarith only [hu,hv,hm,hb,hd,hs]

end Astra.Scheme
