module

public import Astra.Commutation
public import Astra.Reveal

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw

variable {L : Type*} [Fintype L] {X Y : Type*} [Fintype X] [Fintype Y]

namespace FiniteLaw
variable (p : FiniteLaw X)

/-- The Borel distribution of any finite family of simplex-valued messages. -/
def atoms (f : X → Msg L) : Law L :=
  ⟨∑ x, ENNReal.ofReal (p.weight x) • Measure.dirac (f x), by
    constructor
    rw [sum_apply]
    simp only [smul_apply,measure_univ,smul_eq_mul,mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ => p.nonneg x),p.total,ENNReal.ofReal_one]⟩

theorem atoms_int (f : X → Msg L) (g : Msg L → ℝ) :
    ∫ u, g u ∂(p.atoms f).toMeasure = p.expect (fun x => g (f x)) := by
  change ∫ u, g u ∂(∑ x, ENNReal.ofReal (p.weight x) • Measure.dirac (f x)) = _
  rw [integral_finsetSum_measure (fun x _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal (p.nonneg _),
    integral_dirac,smul_eq_mul,expect]

def message (m : FiniteLaw L) : Msg L := ⟨m.weight,m.nonneg,m.total⟩
def belief [DecidableEq L] (f : X → L) : Msg L := (p.output (deterministic f)).message

variable [DecidableEq L]
theorem belief_eval (f : X → L) (g : L → ℝ) :
    ∑ a, (p.belief f).val a * g a = p.expect (fun x => g (f x)) := by
  change (p.output (deterministic f)).expect g = _
  rw [output_expect]; simp only [deterministic_expect]

theorem belief_mean (K : X → FiniteLaw Y) (f : X → L) (a : L) :
    (p.output K).expect (fun y => ((p.posterior K y).belief f).val a) =
      (p.belief f).val a := p.replica_marginal K (fun x => (deterministic f x).weight a)

theorem belief_jensen (K : X → FiniteLaw Y) (f : X → L)
    {g : Msg L → ℝ} (hg : Supported g) :
    g (p.belief f) ≤ p.after K (fun r => g (r.belief f)) := by
  obtain ⟨c,hc,hs⟩ := hg.2 (p.belief f)
  have he (q : FiniteLaw X) : linearTest c (q.belief f) = q.expect (fun x => c (f x)) := by
    rw [← q.belief_eval f c]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← hc,he,← after_linear p K (fun x => c (f x))]
  exact expect_mono _ fun _ => (he _).symm.le.trans (hs _)

end FiniteLaw

variable [DecidableEq L] {n : ℕ} [NeZero n] (p : FiniteLaw (Labels n L))

def siteBelief (i : Fin n) := p.belief (fun x => x i)

def empirical : Law L := (uniform (Fin n)).atoms (siteBelief p)

def avgBelief (K : Labels n L → FiniteLaw Y) : Law L :=
  ((p.output K).bind (fun _ => uniform (Fin n))).atoms
    (fun z => siteBelief (p.posterior K z.1) z.2)

theorem empirical_int (f : Msg L → ℝ) :
    ∫ u, f u ∂(empirical p).toMeasure =
      (uniform (Fin n)).expect (fun i => f (siteBelief p i)) := atoms_int _ _ _

theorem avgBelief_int (K : Labels n L → FiniteLaw Y) (f : Msg L → ℝ) :
    ∫ u, f u ∂(avgBelief p K).toMeasure =
      p.after K (fun r => ∫ u, f u ∂(empirical r).toMeasure) := by
  rw [avgBelief,atoms_int,expect_bind,after]
  simp only [empirical_int]

theorem empirical_le (K : Labels n L → FiniteLaw Y) : Refines (empirical p) (avgBelief p K) := by
  intro f hf
  rw [avgBelief_int,after]
  simp only [empirical_int]
  rw [swap_expect (p.output K) (uniform (Fin n))]
  exact expect_mono _ fun i => p.belief_jensen K (fun x => x i) hf

omit [NeZero n] in
theorem Model.iid_belief (M : Model L) (i : Fin n) :
    siteBelief (M.iid n) i = M.prior.message := by
  ext a
  let f (j : Fin n) (b : L) := if j = i then (if b = a then (1:ℝ) else 0) else 1
  have hh (j : Fin n) : M.prior.expect (f j) = if j = i then M.prior.weight a else 1 := by
    by_cases h : j = i
    · simp [f,h,expect]
    · simp [f,h]
  change (M.iid n).expect (fun x => if x i = a then (1:ℝ) else 0) = M.prior.weight a
  have he (x : Labels n L) : (if x i = a then (1:ℝ) else 0) = ∏ j, f j (x j) := by simp [f]
  rw [funext he,Model.iid,expect_pi_product _ f]
  simp only [hh]; simp

theorem Model.avg_prior (M : Model L) (K : Labels n L → FiniteLaw Y) (a : L) :
    (∫ u, u.val a ∂(avgBelief (M.iid n) K).toMeasure) = M.prior.weight a := by
  rw [avgBelief_int,after]
  simp only [empirical_int]
  rw [swap_expect _ (uniform (Fin n))]
  refine (expect_congr _ (g := fun _ => M.prior.weight a) ?_).trans (expect_const _ _)
  intro i
  exact ((M.iid n).belief_mean K (fun x => x i) a).trans (congrArg (fun u : Msg L => u.val a)
    (M.iid_belief i))

theorem Sym.avg_centered [Nontrivial L] (S : Sym L) (K : Labels n L → FiniteLaw Y) :
    Centered (avgBelief (S.model.iid n) K) :=
  fun a => S.model.avg_prior K a

end Astra
