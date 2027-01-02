module

public import Astra.CurveCut

@[expose] public section
noncomputable section
namespace Astra.Curve
open Filter Topology
variable (L : Type) [Fintype L] [DecidableEq L] [Nontrivial L]
    {b c d : ℝ}

variable (hq : 5 ≤ Fintype.card L) (hb : 0 < b) (hd : b < d)
include hq hb hd

theorem cut_mono : cut L b ≤ cut L d := by
  have hd' := hb.trans hd
  have hc := cut_pos L hq hd'
  apply (weak_iff L hq hb hc).mp
  apply le_trans _ (cut_spec L hq hd').2.le
  apply Sym.signal_order _ _ hq
  rw [signal_eq L hb hc,signal_eq L hd' hc]
  exact div_le_div_of_nonneg_left hc.le (by positivity) (add_le_add_left hd.le _)

theorem cut_ratio : cut L d < d/b * cut L b := by
  have hd' := hb.trans hd
  have hc := cut_pos L hq hb
  have hh : 1 < d/b := (one_lt_div hb).mpr hd
  have hi : 1 < d/b*cut L b := hh.trans_le (le_mul_of_one_le_right (zero_le_one.trans hh.le)
    (cut_spec L hq hb).1.1)
  have he : signal L d (d/b*cut L b) = signal L b (cut L b) := by
    have ht : (signal L d (d/b*cut L b)).r = (signal L b (cut L b)).r := by
      rw [signal_eq L hd' (zero_lt_one.trans hi),signal_eq L hb hc]
      field_simp
    generalize signal L d (d/b*cut L b) = x at *
    generalize signal L b (cut L b) = y at *
    cases x;cases y
    simp only at ht
    congr
  apply (strict_iff L hq hd' (zero_lt_one.trans hi)).mp
  unfold level
  rw [he]
  exact ((cut_spec L hq hb).2).trans_lt (lt_mul_of_one_lt_left hc hh)

theorem boundary_compare :
    boundary L b+(d-b) ≤ boundary L d ∧ boundary L d < d/b*boundary L b := by
  have hh := mul_le_mul_of_nonneg_left (cut_mono L hq hb hd) (qpos L).le
  have hi := mul_lt_mul_of_pos_left (cut_ratio L hq hb hd) (qpos L)
  unfold boundary
  constructor
  · linarith only [hh]
  linarith only [hi,div_mul_cancel₀ d hb.ne']

theorem boundary_ratio : boundary L d/d < boundary L b/b := by
  rw [div_lt_iff₀ (hb.trans hd)]
  exact (boundary_compare L hq hb hd).2.trans_eq (by ring)

end Astra.Curve
