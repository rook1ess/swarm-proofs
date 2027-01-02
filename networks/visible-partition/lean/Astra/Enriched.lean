module

public import Astra.Information

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Direction Binary

namespace Signal
variable {X Y : Type*} [Fintype X] [Fintype Y] (K : Signal X Y) (p : FiniteLaw X)

def empty (X : Type*) : Signal X Unit where
  base := uniform Unit
  lr _ _ := 1
  pos _ _ := one_pos
  avg _ := expect_const _ _

theorem after_empty (F : FiniteLaw X → ℝ) : p.after (empty X).send F = F p := by
  have he (u) : p.posterior (empty X).send u = p := by
    apply ext_weight; intro x
    simp [posterior,send,empty,uniform,output]
  simp only [after,he,expect_const]

theorem after_one (F : FiniteLaw X → ℝ) : p.after (K.copies 1).send F = p.after K.send F := by
  rw [copies_after]
  have he (r : FiniteLaw X) : r.after (K.copies 0).send F = F r := by
    rw [← after_empty r F]
    have hh : ∀ (G : FiniteLaw X → ℝ),
        r.after (K.copies 0).send G = r.after (empty X).send G := by
      intro G
      apply after_equiv _ _ _ (Equiv.ofUnique _ _)
      · intro y; simp [copies,pi,empty,uniform]
      · intro x y; simp [copies,empty]
    rw [after_empty,hh,after_empty]
  simp only [he]

theorem stable_empty {L : Type*} {n : ℕ} : (empty (Labels n L)).Stable 0 0 := by
  constructor
  · intro f hf x
    have he : f = fun _ => f () := by ext y; cases y; rfl
    rw [he]; simp [covariance]
  · intro f hf x i a b; simp [empty,send]

end Signal

namespace Sym
variable {L Y : Type*} [Fintype L] [Fintype Y] [DecidableEq L] [Nontrivial L] (S : Sym L)
    {n : ℕ} [NeZero n] (K : Signal (Labels n L) Y) {t : ℝ}

def data (s : Small (t/n) S.upper) := K.both (S.graphSignal s)

def enrich (t : ℝ) := K.cost (S.model.iid n)/n +
  (S.model.iid n).after K.send (fun p => S.model.graphD p t)

def enrichSlope (t : ℝ) := (S.model.iid n).after K.send (fun p => S.model.graphSlope p t)

omit [NeZero n] in
theorem enrich_empty (t : ℝ) : S.enrich (Signal.empty (Labels n L)) t = S.D n t := by
  rw [enrich,Signal.after_empty,Signal.cost_eq]
  simp only [Signal.mix,Signal.empty,expect_const,Λ,Real.log_one,mul_zero,zero_sub,
    neg_add_cancel,zero_div,zero_add]
  rfl

omit [NeZero n] in
theorem enrich_cost (s : Small (t/n) S.upper) :
    S.enrich K t = (S.data K s).cost (S.model.iid n) / n := by
  rw [enrich,data,Signal.cost_both,add_div]
  simp only [after,← expect_div,S.graph_cost]

omit [NeZero n] in
theorem enrich_deriv (s : Small (t/n) S.upper) :
    HasDerivAt (S.enrich K) (S.enrichSlope K t) t := by
  let p := S.model.iid n
  let f := fun u y => S.model.graphD (p.posterior K.send y) u
  have he := (p.output K.send).hasDerivAt_expect (f := f)
    (fun y => S.model.graph_deriv (p.posterior K.send y) s S.model_limits)
  exact he.const_add _

theorem graph_residual (s : Small (t/n) S.upper) :
    |S.enrichSlope K t - (S.model.iid n).after (S.data K s).send S.model.jointEnergy| ≤
      (t*fee S.lower S.upper + 2*S.upper^2)/n := by
  rw [enrichSlope,data,Signal.after_both,S.graph_send]
  unfold after
  rw [← expect_sub]
  exact abs_expect_le _ fun _ => S.model.slope_error _ s S.lower_pos S.model_limits

theorem pair_residual (B : Signal (Labels n L) Y) :
    ((S.model.iid n).after B.send S.model.jointEnergy -
      (S.model.iid n).after B.send (fun r => S.Hamiltonian (empirical r)))^2 ≤
      S.corrCost * S.gainNoise B 1 := by
  let p := S.model.iid n
  let R := noisy S n
  have he : S.model.productEnergy (n := n) = fun r => S.Hamiltonian (empirical r) :=
    funext (fun r => S.product_exact r)
  rw [← he,gainNoise,Signal.future,Signal.after_both]
  simp only [Signal.after_one]
  unfold after
  rw [← expect_sub,← expect_sub,← expect_mul_left]
  exact (sq_expect_le_expect_sq _ _).trans (expect_mono _ fun _ => S.energy_gain _)

theorem graph_pair_bound (s : Small (t/n) S.upper) :
    |S.enrichSlope K t - (S.model.iid n).after (S.data K s).send
      (fun r => S.Hamiltonian (empirical r))| ≤
      (t*fee S.lower S.upper + 2*S.upper^2)/n +
        Real.sqrt (S.corrCost * S.gainNoise (S.data K s) 1) := by
  apply (abs_sub_le _ ((S.model.iid n).after (S.data K s).send S.model.jointEnergy) _).trans
  exact add_le_add (S.graph_residual K s)
    (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (S.pair_residual _))

theorem graph_mark (s : Small (t/n) S.upper) {Z : Type*} [Fintype Z] (D : Direction L Z) :
    S.enrich (K.both (D.mark S n)) t - S.enrich K t =
      S.coupling (avgBelief (S.model.iid n) (S.data K s).send) D.law / n := by
  have he : (S.data (K.both (D.mark S n)) s).cost (S.model.iid n) =
      ((S.data K s).both (D.mark S n)).cost (S.model.iid n) := by
    simp only [data,Signal.cost_both,Signal.after_both]
    unfold after
    have h (r : FiniteLaw (Labels n L)) := (D.mark S n).cost_both_comm (S.graphSignal s) r
    simp only [Signal.cost_both,after] at h
    simp only [add_assoc,← expect_add]
    congr 1
    apply expect_congr
    intro y
    exact h _
  rw [S.enrich_cost _ s,S.enrich_cost K s,he,Signal.cost_both,D.after_mark,
    ← sub_div,add_sub_cancel_left]

end Sym
end Astra
