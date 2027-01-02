module

public import Astra.GraphSignal

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw MeasureTheory Function

structure Direction (L Y : Type*) [Fintype L] [Fintype Y] where
  base : FiniteLaw Y
  msg : Y → Msg L
  balanced : Centered (base.atoms msg)

namespace Direction
variable {L Y : Type*} [Fintype L] [Fintype Y] (D : Direction L Y) (S : Sym L)

def law := D.base.atoms D.msg

theorem law_centered : Centered D.law := D.balanced

def noisyLabel (L : Type*) [Fintype L] [DecidableEq L] [Nonempty L] : Direction L L where
  base := uniform L
  msg := vertex
  balanced := by
    intro a
    rw [atoms_int,expect_uniform]; simp [vertex,qreal]

theorem noisyLabel_law [DecidableEq L] [Nonempty L] :
    (noisyLabel L).law = reveal L := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [law,atoms_int,reveal_int,noisyLabel,expect_uniform]; rfl

def mark (n : ℕ) [NeZero n] : Signal (Labels n L) (Fin n × Y) where
  base := (uniform (Fin n)).bind fun _ => D.base
  lr x z := S.row (x z.1) (D.msg z.2)
  pos _ _ := S.row_pos _ _
  avg x := by
    let : Nonempty L := ⟨x 0⟩
    have h (a : L) : D.base.expect (fun y => S.row a (D.msg y)) = 1 := by
      rw [← atoms_int D.base D.msg (S.row a)]
      exact S.row_mean D.balanced a
    rw [expect_bind]
    simp only [h,expect_const]

variable {n : ℕ} [NeZero n] (p : FiniteLaw (Labels n L))
variable [DecidableEq L]

theorem mark_mix (i : Fin n) (y : Y) :
    (D.mark S n).mix p (i,y) = S.link (siteBelief p i) (D.msg y) := by
  rw [S.link_rows]
  exact (p.belief_eval (fun x => x i) (fun a => S.row a (D.msg y))).symm

theorem mark_cost :
    (D.mark S n).cost p = S.coupling (empirical p) D.law := by
  rw [Signal.cost_eq,Sym.coupling,empirical_int,law]
  change ((uniform (Fin n)).bind fun _ => D.base).expect _ = _
  rw [expect_bind]
  simp only [mark_mix,atoms_int]

theorem after_mark {Z : Type*} [Fintype Z] (K : Labels n L → FiniteLaw Z) :
    p.after K (D.mark S n).cost = S.coupling (avgBelief p K) D.law := by
  rw [S.coupling_mean]
  exact expect_congr _ fun _ => D.mark_cost S _

variable [Nontrivial L]

omit [DecidableEq L] in
theorem row_log (a : L) (u : Msg L) : |Real.log (S.row a u)| ≤ S.width := by
  refine S.log_bound ⟨?_,by linarith [S.row_upper a u,S.upper_ge]⟩
  unfold Sym.row Sym.lower
  nlinarith [S.hr.2,mul_nonneg S.hr.1.le (mul_nonneg (qpos L).le (u.property.1 a))]

omit [DecidableEq L] in
theorem mark_osc {f : Fin n × Y → ℝ} (hf : (D.mark S n).Controlled f)
    (u v : Fin n × Y) : |f u - f v| ≤ 2*S.width := by
  apply hf
  intro x
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (row_log S _ _) (row_log S _ _)

omit [DecidableEq L] in
theorem mark_stable : (D.mark S n).Stable ((2*S.width)^2) (2*S.width/n) := by
  constructor
  · intro f hf x
    let q := (D.mark S n).send x
    have hh (u) : |f u - q.expect f| ≤ 2*S.width := by
      rw [← q.expect_const (f u),← expect_sub]
      exact q.abs_expect_le fun v => D.mark_osc S hf u v
    rw [covariance_centered]
    exact (expect_mono _ (fun u => by rw [← sq]
                                      exact sq_le_sq.mpr ((hh u).trans (le_abs_self _)))).trans_eq
      (expect_const q _)
  intro f hf x i a b
  let r (j : Fin n) (d : L) := D.base.expect fun y => S.row d (D.msg y)*f (j,y)
  have he (u : Labels n L) : ((D.mark S n).send u).expect f =
      (∑ j, r j (u j))/n := by
    rw [Signal.send_expect]
    unfold mark
    rw [expect_bind,expect_uniform,Fintype.card_fin]
  dsimp only
  rw [he,he,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · rw [update_self,update_self]
    let R (d : L) : FiniteLaw Y :=
      ⟨fun y => D.base.weight y * S.row d (D.msg y),
        fun y => mul_nonneg (D.base.nonneg _) (S.row_pos _ _).le,
        by
          change D.base.expect (fun y => S.row d (D.msg y)) = 1
          rw [← atoms_int D.base D.msg (S.row d)]
          exact S.row_mean D.balanced d⟩
    have hr (d) : r i d = (R d).expect (fun y => f (i,y)) := by
      simp only [r,R,expect,mul_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [hr,hr,← (R a).expect_const ((R b).expect _),← expect_sub]
    apply abs_expect_le
    intro y
    rw [← (R b).expect_const (f (i,y)),← expect_sub]
    exact abs_expect_le _ fun z => D.mark_osc S hf _ _
  · exact fun _ _ h => by simp [update_of_ne h]
  · simp

end Direction
end Astra
