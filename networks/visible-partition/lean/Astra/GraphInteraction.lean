module

public import Astra.Empirical

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory FiniteLaw Binary

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
  {n : ℕ} [NeZero n] (p : FiniteLaw (Labels n L))

theorem model_limits : S.model.Limits S.lower S.upper := by
  intro a b
  change 1-S.r ≤ 1+S.r*C a b ∧ 1+S.r*C a b ≤ 1+S.r*(qreal L-1)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (C_min a b) S.hr.1.le]
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (C_max _ _) S.hr.1.le) _

omit [NeZero n] in
theorem row_predict (j : Fin n) (a : L) :
    S.row a (siteBelief p j) = p.expect (fun x => S.model.kernel a (x j)) := by
  rw [← p.belief_eval (fun x => x j) (fun b => S.model.kernel a b)]
  let v := siteBelief p j
  have he (b : L) : v.val b * S.model.kernel a b =
      (1-S.r)*v.val b + (if a = b then S.r * qreal L * v.val b else 0) := by
    change v.val b*(1+S.r*C a b) = _
    unfold C; split <;> ring
  change S.row a v = ∑ b, v.val b * S.model.kernel a b
  rw [row]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,v.property.2,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte]
  ring

omit [NeZero n] in
theorem link_predict (i j : Fin n) :
    S.link (siteBelief p i) (siteBelief p j) = S.model.proxy p i j := by
  rw [link_rows]
  simp only [S.row_predict]
  rw [siteBelief,p.belief_eval (fun x => x i)
    (fun a => p.expect (fun x => S.model.kernel a (x j)))]
  exact p.swap_expect p (fun x z => S.model.kernel (x i) (z j))

theorem product_exact : S.model.productEnergy p = S.coupling (empirical p) (empirical p)/2 := by
  simp only [coupling,empirical_int,S.link_predict,Model.productEnergy]

def Hamiltonian (μ : Law L) := S.coupling μ μ / 2

theorem posterior_slope {t : ℝ} (ht : 0 < t) (hn : S.regular n t) :
    (S.model.graphSlope p t - S.model.observe p t (fun r => S.Hamiltonian (empirical r)))^2 ≤
    (S.width^2/2) *
      (S.model.observe p t (fun r => pin r S.model.monitor) - S.model.observe p t S.model.monitor)
        + 2*((t*fee S.lower S.upper + 2*S.upper^2)/n)^2 := by
  have he : S.model.productEnergy (n := n) = fun r => S.Hamiltonian (empirical r) :=
    funext (fun r => S.product_exact r)
  rw [← he]
  exact S.model.slope_pinned p (S.small ht hn) S.lower_pos S.model_limits

variable {Y : Type*} [Fintype Y]

omit [Nontrivial L] in
theorem probe_mean (K : Labels n L → FiniteLaw Y) (u : Msg L) :
    S.probe (avgBelief p K) u = p.after K (fun r => S.probe (empirical r) u) :=
  avgBelief_int p K (fun v => Λ (S.link u v))

omit [Nontrivial L] in
theorem coupling_mean (K : Labels n L → FiniteLaw Y) (ν : Law L) :
    S.coupling (avgBelief p K) ν = p.after K (fun r => S.coupling (empirical r) ν) :=
  avgBelief_int p K (S.probe ν)

def deviation (K : Labels n L → FiniteLaw Y) (r : FiniteLaw (Labels n L)) :=
  S.coupling (empirical r) (empirical r) - S.coupling (avgBelief p K) (empirical r)

omit [Nontrivial L] in
theorem decompose (K : Labels n L → FiniteLaw Y) :
    p.after K (fun r => S.Hamiltonian (empirical r)) - S.Hamiltonian (avgBelief p K) =
      p.after K (S.deviation p K)/2 := by
  have h : p.after K (fun r => S.coupling (avgBelief p K) (empirical r)) =
      S.coupling (avgBelief p K) (avgBelief p K) := by
    simp only [S.coupling_comm (avgBelief p K) (empirical _)]
    exact (S.coupling_mean p K _).symm
  unfold deviation Hamiltonian after
  rw [expect_sub,expect_div,sub_div]
  unfold after at h
  rw [h]

end Astra.Sym
