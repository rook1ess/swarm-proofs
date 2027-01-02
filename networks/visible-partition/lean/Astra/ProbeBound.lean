module

public import Astra.NoiseOrder

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Direction

namespace Signal
variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]
    (B : Signal X V) (p : FiniteLaw X) {K : Signal X Y} {R : Signal X Z}

def future (K : Signal X Y) (k : ℕ) :=
  p.after (B.both (K.copies k)).send K.cost

theorem future_bound (K : Signal X Y) {h : ℝ} (hh : 1 ≤ h) (hb : ∀ x y, K.lr x y ≤ h)
    (k : ℕ) : B.future p K k ∈ Set.Icc 0 (4*h^2) :=
  p.after_interval _ fun r => ⟨K.cost_nonneg r,K.cost_cap r hh hb⟩

theorem future_zero (K : Signal X Y) :
    B.future p K 0 = p.after B.send K.cost := by
  rw [future,after_both]
  apply expect_congr
  intro v
  let r := p.posterior B.send v
  have he (y : Fin 0 → Y) : r.posterior (K.copies 0).send y = r := by
    have ho : (r.output (K.copies 0).send).weight y = 1 := by
      simp [output,send,copies,pi]
    apply ext_weight
    intro x
    simpa [ho,send,copies,pi,output] using r.bayes (K.copies 0).send x y
  change r.after (K.copies 0).send K.cost = _
  simp only [after,he,expect_const,r]

theorem future_dominate (h : Garbled K.send R.send) (k : ℕ) :
    B.future p K k - p.after B.send K.cost ≤
    B.future p R k - p.after B.send R.cost := by
  rw [future,future,after_both,after_both]
  unfold after
  rw [← expect_sub,← expect_sub]
  exact expect_mono _ fun _ => gain_dominate _ h k

end Signal

namespace Sym
variable {L Y V : Type*} [Fintype L] [Fintype Y] [Fintype V] [DecidableEq L] [Nontrivial L]
  (S : Sym L) {n : ℕ} [NeZero n] (B : Signal (Labels n L) V) {v d : ℝ}

def extraVariance (n k : ℕ) (v d : ℝ) :=
  v + k*(2*S.width)^2 + n*(d + k*(2*S.width/n))^2

def errTerm (n k : ℕ) (v d : ℝ) :=
  Real.sqrt (2*(S.extraVariance n k v d + (v + n*d^2)))

def gainNoise (k : ℕ) :=
  B.future (S.model.iid n) (noisy S n) k - (S.model.iid n).after B.send (noisy S n).cost

def oscillation (ν : Law L) :=
  (S.model.iid n).after B.send fun r =>
    |S.coupling (empirical r) ν - S.coupling (avgBelief (S.model.iid n) B.send) ν|

theorem probe_bound (hb : B.Stable v d) (D : Direction L Y) (k : ℕ) :
    k * S.oscillation B D.law ≤ S.errTerm n k v d + 2*k*S.gainNoise B k := by
  let p := S.model.iid n
  let A := D.mark S n
  have he : S.oscillation B D.law = B.fluct A p := by
    unfold oscillation Signal.fluct A p
    rw [D.after_mark S _ B.send]
    simp only [after,D.mark_cost]
  have ha := B.stable_both _ hb (Signal.stable_copies A (D.mark_stable S) k)
  have h₁ : (B.both (A.copies k)).variance p ≤ S.extraVariance n k v d :=
    Signal.stable_variance _ ha S.model.prior
  have h₂ : B.variance p ≤ v + n*d^2 := B.stable_variance hb S.model.prior
  rw [he]
  refine (B.fluct_coarse A p k).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (B.future_dominate p (D.mark_garbled S n) k) (by positivity)))
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))

end Sym
end Astra
