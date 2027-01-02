module

public import Astra.FiniteGame

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L]
    {α : Type} {l : Filter α} {X : α → Sym L} {S : Sym L}
    {M H : ℕ} {Q : IntegralRule L}

/-- Closure under pointwise limits, only required for the finite sums in a rule. -/
def StableRule (l : Filter α) (Q : IntegralRule L) :=
  ∀ (f : α → Msg L → ℝ) (g : Msg L → ℝ),
    (∀ x, Tendsto (fun a => f a x) l (𝓝 (g x))) → Tendsto (fun a => Q (f a)) l (𝓝 (Q g))

omit [DecidableEq L] [Nontrivial L] in
theorem zero_stable : StableRule l (fun _ : Msg L → ℝ => 0) :=
  fun _ _ _ => tendsto_const_nhds

theorem table_stable (u : Action L M H) : StableRule l (tableRule u) := by
  intro f g h
  unfold tableRule expect
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (h (tablePoint i))

theorem extra_stable (n : ℕ) (h : StableRule l Q) (u : Action L M H) :
    StableRule l (extra n Q u) := by
  intro f g he
  exact (h f g he).add (tendsto_const_nhds.mul (table_stable u f g he))

omit [DecidableEq L] in
theorem leaf_stable (h : StableRule l Q) (t : ℝ) :
    StableRule l (leafRule Q t) := by
  intro f g he
  exact ((h f g he).add (he (origin L))).div_const _

omit [DecidableEq L] in
theorem fold_limit (h : StableRule l Q) (k : ℕ)
    (f : α → Children L k → ℝ) (g : Children L k → ℝ)
    (hf : ∀ v, Tendsto (fun a => f a v) l (𝓝 (g v))) :
    Tendsto (fun a => drawFold Q k (f a)) l (𝓝 (drawFold Q k g)) := by
  induction k with
  | zero => exact hf _
  | succ k ih =>
    simp only [drawFold]
    apply ih
    intro v
    exact h _ _ fun y => hf (Fin.cons y v)

theorem lambda_limit {x : α → ℝ} {y : ℝ} (hh : Tendsto x l (𝓝 y)) (hy : 0 < y) :
    Tendsto (fun a => Λ (x a)) l (𝓝 (Λ y)) :=
  ((hh.mul (hh.log hy.ne')).sub hh).add tendsto_const_nhds

variable (hx : Tendsto (fun a => (X a).r) l (𝓝 S.r))
include hx

theorem interaction_limit (u v : Action L M H) :
    Tendsto (fun a => interaction (X a) u v) l (𝓝 (interaction S u v)) := by
  unfold interaction
  apply table_stable u
  intro x
  apply table_stable v
  intro y
  exact lambda_limit (tendsto_const_nhds.add (hx.mul tendsto_const_nhds)) (S.link_pos x y)

omit [DecidableEq L] in
theorem leaf_limit (h : StableRule l Q) (J : ℕ) (r : ℝ) :
    Tendsto (fun a => leaf (X a) J Q r) l (𝓝 (leaf S J Q r)) := by
  unfold leaf
  apply tendsto_finsetSum
  intro k _
  apply Tendsto.const_mul
  apply fold_limit (leaf_stable h _)
  intro v
  apply lambda_limit _ (S.norm_pos v)
  unfold Sym.norm
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  unfold Sym.branch
  apply tendsto_finsetProd
  exact fun j _ => tendsto_const_nhds.add (hx.mul tendsto_const_nhds)

end Astra.Scheme
