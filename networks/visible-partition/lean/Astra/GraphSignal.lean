module

public import Astra.Stability
public import Astra.GraphInteraction

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Function Binary

namespace Binary
variable {X I : Type*} [Fintype I] [DecidableEq I] {t h : ℝ} {w : X → I → ℝ}
  (s : Small t h) (hw : Bounded w h)

def signal : Signal X (Obs I) where
  base := trial (fun _ => 1) t
  lr x g := (trial (w x) t).weight g / nullMass I t g
  pos x g := div_pos (trial_pos (valid s hw x) _) (null_pos s.domain _)
  avg x := by
    change ∑ g, nullMass I t g * ((trial (w x) t).weight g / nullMass I t g) = _
    simp only [mul_div_cancel₀ _ (null_pos s.domain _).ne',total]

theorem signal_send : (signal s hw).send = kernel w t := by
  funext x; apply ext_weight; intro g
  exact mul_div_cancel₀ _ (null_pos s.domain g).ne'

theorem signal_cost [Fintype X] (p : FiniteLaw X) :
    (signal s hw).cost p = divergence p w t := by
  rw [Signal.cost_eq,divergence,kl,perspective]
  have he (g : Obs I) : (signal s hw).mix p g = mass p w t g/nullMass I t g :=
    p.expect_div (fun x => (trial (w x) t).weight g) _
  simp only [he]; rfl

theorem signal_flip (x : X) (g : Obs I) (i : I) (hg : g i = false) :
    Real.log ((signal s hw).lr x (toggle i g)) - Real.log ((signal s hw).lr x g) =
      Real.log (oddsRatio t (w x i)) := by
  rw [← Real.log_div ((signal s hw).pos x _).ne' ((signal s hw).pos x _).ne']
  congr 1
  simp only [signal,trial_odds (valid s hw x) _ _ hg,null_odds s.domain _ _ hg,oddsRatio]
  have h₁ := trial_pos (valid s hw x) g
  have h₂ := null_pos s.domain g
  have ht := s.pos
  have ht' := sub_pos.mpr s.domain.2
  field_simp

end Binary

namespace Sym
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
  {n : ℕ} {t : ℝ} (s : Small (t/n) S.upper)

def graphSignal := signal s (S.bounded n)

theorem graph_send : (S.graphSignal s).send = S.model.channel t := by
  rw [graphSignal,signal_send,S.model.channel_eq]

theorem graph_cost (p : FiniteLaw (Labels n L)) :
    (S.graphSignal s).cost p / n = S.model.graphD p t := by
  rw [graphSignal,signal_cost]; rfl

theorem graph_osc {f : Graph n → ℝ} (h : (S.graphSignal s).Controlled f) :
    Osc f (fun _ => S.width) := by
  intro g i a b
  have he : |f (update g i true) - f (update g i false)| ≤ S.width := by
    apply h
    intro x
    have hs := signal_flip s (S.bounded n) x (update g i false) i (update_self _ _ _)
    simp only [toggle,update_self,Bool.not_false,update_idem] at hs
    unfold graphSignal
    rw [hs]
    have hw := S.model.bounded_weights S.model_limits x i
    have hx := S.bounded n x i
    apply S.log_bound
    refine ⟨?_,(odds_bounds s hx.1 hx.2).2⟩
    rw [oddsRatio,le_div_iff₀ (by linarith [s.bound hx.2])]
    nlinarith [mul_le_mul_of_nonneg_right s.half hx.1.le,hw.1,
      mul_nonneg S.lower_pos.le (mul_pos s.pos hx.1).le]
  cases a <;> cases b
  · simpa using S.width_pos.le
  · rw [abs_sub_comm]; exact he
  · exact he
  · simpa using S.width_pos.le

theorem graph_stable [NeZero n] : (S.graphSignal s).Stable
    (n*(t*S.upper*S.width^2)) (t*S.upper*S.width) := by
  constructor
  · intro f hf x
    rw [graph_send,Model.channel_eq]
    refine (trial_variance s (S.bounded n x) (S.graph_osc s hf)).trans ?_
    have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    refine (mul_le_mul_of_nonneg_right (edge_count n)
      (mul_nonneg (mul_nonneg s.pos.le s.hpos.le) (sq_nonneg _))).trans_eq ?_
    field_simp
  · intro f hf
    rw [graph_send]
    exact S.label_osc s S.width_pos.le (S.graph_osc s hf)

end Sym
end Astra
