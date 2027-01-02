module
public import Visibility.MixingPower

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable (M : SBM L)

def columnMean (w : Msg L) (j : L) := M.field j w

theorem column_box (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (w : Msg L) :
    Box d b (columnMean M w) := fun j => range_mean (g := M.kernel j) (hw j) w

theorem column_link (w u : Msg L) :
    linearTest (columnMean M w) u = M.link w u :=
  (M.link_linear u w).trans (M.link_comm _ _)

def entry (w : Msg L) (i j : L) := w.val i * M.kernel i j / columnMean M w j

theorem entry_sum (w : Msg L) (j : L) : ∑ i, entry M w i j = 1 := by
  unfold entry
  rw [← Finset.sum_div]
  have h : (∑ i, w.val i*M.kernel i j) = M.field j w := by
    exact Finset.sum_congr rfl fun i _ => by rw [M.symmetric i j,mul_comm]
  rw [h]
  exact div_self (M.field_pos j w).ne'

theorem entry_floor (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (w : Msg L) (i j : L) :
    d/b*w.val i ≤ entry M w i j := by
  unfold entry
  rw [div_mul_eq_mul_div,mul_comm d]
  have hp := hd.trans_le (column_box M hw w j).1
  apply (div_le_div_of_nonneg_left (mul_nonneg (w.property.1 _) hd.le)
    hp (column_box M hw w j).2).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw i j).1 (w.property.1 _)) hp.le

def stochastic (hd : 0 < d) (hb : d ≤ b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (w : Msg L) : Mixer L (d/b) where
  common i := d/b*w.val i
  rest i j := entry M w i j-d/b*w.val i
  nonneg i := mul_nonneg (div_nonneg hd.le (hd.le.trans hb)) (w.property.1 _)
  valid i j := sub_nonneg.mpr (entry_floor M hd hw w i j)
  mass := by rw [← Finset.mul_sum,w.property.2,mul_one]
  column j := by rw [Finset.sum_sub_distrib,entry_sum,← Finset.mul_sum,w.property.2,mul_one]

theorem mix_formula (hd : 0 < d) (hb : d ≤ b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (w u : Msg L) (i : L) :
    (stochastic M hd hb hw w).output hd (columnMean M w) i u =
      w.val i * M.field i u / M.link w u := by
  let G := columnMean M w
  have hg := column_box M hw w
  have h₀ : ∑ j, entry M w i j * ratio d G j u =
      w.val i * M.field i u / M.link w u := by
    rw [SBM.field,linearTest,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry,ratio_eq hd hg,column_link]
    have he := M.field_pos j w
    unfold columnMean
    field_simp
  unfold Mixer.output
  simp only [stochastic,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
    smul_eq_mul,mul_one,ContinuousMap.sum_apply,factor_apply,sub_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,ratio_sum hd hg]
  linarith only [show ∑ j, entry M w i j * ratio d (columnMean M w) j u = _ from h₀]

end ReplicaMetric
end Visibility
