module

public import Astra.FiniteProbes

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Binary Direction
variable {L V : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype V]
  (S : Sym L) {n : ℕ} [NeZero n] (B : Signal (Labels n L) V)
  {v d ε c t : ℝ} {T : Finset (Msg L)}

def probeTax (v d : ℝ) (k : ℕ) := S.errTerm n k v d / k + 2*S.gainNoise B k

theorem probe_tax (hb : B.Stable v d) {Y : Type*} [Fintype Y] (D : Direction L Y)
    (k : ℕ) [NeZero k] : S.oscillation B D.law ≤ S.probeTax B v d k := by
  have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  apply le_of_mul_le_mul_left _ hk
  refine (S.probe_bound B hb D k).trans_eq ?_
  rw [probeTax,mul_add,mul_div_cancel₀ _ hk.ne']; ring

theorem test_sum_bound (hb : B.Stable v d) (hc : Tiny L c) (T : Finset (Msg L))
    (k : ℕ) [NeZero k] :
    (S.model.iid n).after B.send (fun r =>
      S.testSum hc T (empirical r) (avgBelief (S.model.iid n) B.send)) ≤
      T.card * S.probeTax B v d k := by
  let p := S.model.iid n
  let μ := avgBelief p B.send
  unfold testSum after
  rw [expect_finset_sum _ T (fun x y =>
    |S.coupling (empirical (p.posterior B.send y)) (hc.point x).law -
      S.coupling μ (hc.point x).law|)]
  have he := Finset.sum_le_sum (s := T) fun x _ => S.probe_tax B hb (hc.point x) k
  rw [Finset.sum_const,nsmul_eq_mul] at he
  exact he

theorem hamiltonian_error (hb : B.Stable v d) (hc : Tiny L c) (hT : S.ProbeNet ε T)
    (k : ℕ) [NeZero k] :
    |(S.model.iid n).after B.send (fun r => S.Hamiltonian (empirical r)) -
      S.Hamiltonian (avgBelief (S.model.iid n) B.send)| ≤
      T.card/(2*c)*S.probeTax B v d k + 2*c*S.upper^2 + ε := by
  let p := S.model.iid n
  let μ := avgBelief p B.send
  have he (y : V) :
      c * |S.deviation p B.send (p.posterior B.send y)| ≤
      S.testSum hc T (empirical (p.posterior B.send y)) μ + (2*c*S.upper)^2 + 2*c*ε :=
    S.uniform_coupling hc hT _ _ _
  have h := (p.output B.send).expect_mono he
  rw [expect_mul_left,expect_add,expect_add,expect_const,expect_const] at h
  have hv : |p.after B.send (S.deviation p B.send)| ≤ (p.output B.send).expect
      (fun y => |S.deviation p B.send (p.posterior B.send y)|) :=
    abs_expect_dom _ fun _ => le_rfl
  have hs := S.test_sum_bound B hb hc T k
  unfold after at hs
  rw [S.decompose,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have hl := (mul_le_mul_of_nonneg_left hv hc.pos.le).trans h
  have hr := hl.trans (add_le_add_left (add_le_add_left hs _) _)
  apply le_of_mul_le_mul_left _ (show 0 < 2*c from mul_pos two_pos hc.pos)
  rw [mul_add,mul_add,← mul_assoc,mul_div_cancel₀ _ (mul_pos two_pos hc.pos).ne']
  change 2*c*(|p.after B.send (S.deviation p B.send)| / 2) ≤ _
  linarith

def graphV (n : ℕ) (t : ℝ) := n*(t*S.upper*S.width^2)
def graphShift (t : ℝ) := t*S.upper*S.width

/-- Pointwise bound on the enriched derivative for a Bernoulli simple graph.
    The correction is expressed solely in terms of further noisy labels. -/
theorem local_bound (s : Small (t/n) S.upper) (hb : B.Stable v d)
    (hc : Tiny L c) (hT : S.ProbeNet ε T) (k : ℕ) [NeZero k] :
    |S.enrichSlope B t - S.Hamiltonian (avgBelief (S.model.iid n) (S.data B s).send)| ≤
      (t*fee S.lower S.upper + 2*S.upper^2)/n +
      Real.sqrt (S.corrCost * S.gainNoise (S.data B s) 1) +
      (T.card/(2*c)*S.probeTax (S.data B s) (v+S.graphV n t) (d+S.graphShift t) k +
        2*c*S.upper^2 + ε) := by
  have ha := B.stable_both _ hb (S.graph_stable s)
  exact (abs_sub_le _ ((S.model.iid n).after (S.data B s).send
    (fun r => S.Hamiltonian (empirical r))) _).trans (add_le_add
      (S.graph_pair_bound B s) (S.hamiltonian_error (S.data B s) ha hc hT k))

end Astra.Sym
