module

public import Astra.Movement

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Direction Signal

variable {L : Type} [Fintype L] [DecidableEq L] {n : ℕ} [NeZero n]
  (p q r : FiniteLaw (Labels n L))

def sitesGap :=
  (uniform (Fin n)).expect fun i => msgGap (siteBelief p i) (siteBelief q i)

theorem sitesGap_nonneg : 0 ≤ sitesGap p q :=
  expect_nonneg _ fun _ => msgGap_nonneg _ _

theorem sitesGap_symm : sitesGap p q = sitesGap q p :=
  expect_congr _ fun _ => msgGap_symm _ _

theorem sitesGap_triangle : sitesGap p r ≤ sitesGap p q + sitesGap q r := by
  unfold sitesGap
  rw [← expect_add]
  exact expect_mono _ fun i => msgGap_triangle _ (siteBelief q i) _

theorem site_gap_test {k : ℕ} {f : Msg L → ℝ} (hf : SampleTest k f) :
    |gapEval (empirical p) (empirical q) f| ≤ k*sitesGap p q := by
  rw [gapEval,empirical_int,empirical_int,← expect_sub,sitesGap,← expect_mul_left]
  exact abs_expect_dom _ fun i => hf.lip _ _

variable [Nontrivial L]
namespace Sym
variable (S : Sym L) {t : ℝ} (s : Binary.Small (t/n) S.upper)
omit [DecidableEq L] in
theorem row_gap (u v : Msg L) :
    (uniform L).expect (fun a => |S.row a u-S.row a v|) = S.r*msgGap u v := by
  have he a : |S.row a u-S.row a v| = S.r*qreal L* |u.val a-v.val a| := by
    rw [show S.row a u-S.row a v = S.r*qreal L*(u.val a-v.val a) by unfold row; ring,
      abs_mul,abs_of_pos (mul_pos S.hr.1 (qpos L))]
  rw [expect_uniform]
  simp only [he,← Finset.mul_sum]
  change S.r*qreal L*msgGap u v/qreal L = _
  have := qpos L
  field_simp

theorem sep_sites :
    (Direction.noisy S n).separation p q = S.r*sitesGap p q := by
  let N := Direction.noisy S n
  have he r i a : N.mix r (i,a) = S.row a (siteBelief r i) := by
    exact ((noisyLabel L).mark_mix S r i a).trans
      ((S.link_comm _ _).trans (S.vertex_link _ _))
  change ((uniform (Fin n)).bind fun _ => uniform L).expect
    (fun z => |N.mix q z-N.mix p z|) = _
  rw [expect_bind,sitesGap_symm]
  simp only [he,row_gap,expect_mul_left,sitesGap]

theorem move_star (a : L) :
    p.after (S.childRead s p a).send (sitesGap p) ≤
      Real.sqrt (momentCost (S.maxCoef t) S.upper*(Direction.noisy S n).corr p)/S.r := by
  rw [le_div_iff₀ S.hr.1,mul_comm,← after_mul]
  have he := (Direction.noisy S n).mean_move_bound (S.childRead s p a) p
  have hb := S.child_moment s p a
  rw [funext (fun q => S.sep_sites p q)] at he
  exact he.trans (Real.sqrt_le_sqrt ((le_add_of_nonneg_left
    ((S.childRead s p a).chi_nonneg p)).trans hb))

theorem move_mark {Y : Type} [Fintype Y] (D : Direction L Y) :
    p.after (D.mark S n).send (sitesGap p) ≤ Real.sqrt ((Direction.noisy S n).corr p)/S.r := by
  rw [le_div_iff₀ S.hr.1,mul_comm,← after_mul]
  have he := (Direction.noisy S n).move_garbled p (D.mark_garbled S n)
  rw [funext (fun q => S.sep_sites p q)] at he
  exact he

end Sym
end Astra
