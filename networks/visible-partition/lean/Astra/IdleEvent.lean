module

public import Astra.BlankBit

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Signal

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  (p : FiniteLaw X) (K : X → FiniteLaw Y) (N : Signal X Z)

theorem FiniteLaw.weight_le_one (p : FiniteLaw X) (x : X) : p.weight x ≤ 1 :=
  (Finset.single_le_sum (f := p.weight) (fun i _ => p.nonneg i)
    (Finset.mem_univ x)).trans_eq p.total

theorem event_dom {γ : ℝ} (hg : 0 < γ) {y : Y} (hy : ∀ x, γ ≤ (K x).weight y) :
    p.Dom (p.posterior K y) γ⁻¹ := by
  intro x
  rw [← mul_le_mul_iff_right₀ hg,mul_inv_cancel_left₀ hg.ne',mul_comm γ]
  exact (mul_le_mul_of_nonneg_left (hy x) (p.nonneg x)).trans
    ((p.bayes K x y).symm.le.trans (mul_le_of_le_one_left
      ((p.posterior K y).nonneg _) ((p.output K).weight_le_one _)))

theorem corr_event {γ : ℝ} (hg : 0 < γ) {y : Y} (hy : ∀ x, γ ≤ (K x).weight y) :
    N.corr p ≤ (γ⁻¹)^3*p.after K N.corr := by
  have hh : γ ≤ (p.output K).weight y :=
    (p.expect_const _).symm.le.trans (p.expect_mono hy)
  have he : γ*N.corr (p.posterior K y) ≤ p.after K N.corr := by
    apply (mul_le_mul_of_nonneg_right hh (N.corr_nonneg _)).trans
    exact Finset.single_le_sum (f := fun u => (p.output K).weight u*N.corr (p.posterior K u))
      (fun u _ => mul_nonneg ((p.output K).nonneg u) (N.corr_nonneg _)) (Finset.mem_univ y)
  apply (N.corr_dom (inv_pos.mpr hg).le (event_dom p K hg hy)).trans
  rw [pow_succ γ⁻¹ 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hg).mpr he) (sq_nonneg _)

variable (R : Signal X Y) {l h : ℝ}

theorem revision_dom (hl : 0 < l) (hb : ∀ x y, R.lr x y ∈ Set.Icc l h) (y : Y) :
    p.Dom (R.revise p y) (h/l) ∧ (R.revise p y).Dom p (h/l) := by
  have hv := R.mix_interval p hb y
  have hh := hl.trans_le (hv.1.trans hv.2)
  have hp := R.mix_pos p y
  constructor
  · intro x
    change p.weight x ≤ _*(p.weight x*R.lr x y/R.mix p y)
    rw [← mul_div_assoc,le_div_iff₀ hp,div_mul_eq_mul_div,le_div_iff₀ hl]
    have hf := mul_le_mul hv.2 (hb x y).1 hl.le hh.le
    nlinarith only [mul_le_mul_of_nonneg_left hf (p.nonneg x)]
  · intro x
    change p.weight x*R.lr x y/R.mix p y ≤ _*p.weight x
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hp hl]
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul (hb x y).2 hv.1 hl.le hh.le) (p.nonneg x)]

theorem corr_read (hl : 0 < l) (hh : 0 < h) (hb : ∀ x y, R.lr x y ∈ Set.Icc l h) :
    N.corr p ≤ (h/l)^2*p.after R.send N.corr ∧
    p.after R.send N.corr ≤ (h/l)^2*N.corr p := by
  rw [← R.revise_after,← expect_mul_left]
  constructor
  · apply (le_of_eq ((p.output R.send).expect_const _).symm).trans
    exact expect_mono _ fun y => N.corr_dom (by positivity) (revision_dom p R hl hb y).1
  · exact (expect_mono _ fun y => N.corr_dom (by positivity)
      (revision_dom p R hl hb y).2).trans_eq (expect_const _ _)

end Astra
