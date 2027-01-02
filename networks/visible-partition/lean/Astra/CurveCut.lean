module

public import Astra.CurveRoot

@[expose] public section
noncomputable section
namespace Astra.Curve
open Filter Topology
variable (L : Type) [Fintype L] [DecidableEq L] [Nontrivial L]
    {b c d : ℝ}

def cut (b : ℝ) := sInf {c : ℝ | 0 < c ∧ level L b c < c}
def boundary (b : ℝ) := b+qreal L*cut L b

variable (hq : 5 ≤ Fintype.card L) (hb : 0 < b)
include hq hb

theorem cut_spec : cut L b ∈ Set.Icc (1:ℝ) (b+1) ∧ level L b (cut L b) = cut L b := by
  obtain ⟨r,hr,he⟩ := has_root L hq hb
  have hp := zero_lt_one.trans_le hr.1
  have hi : {c : ℝ | 0 < c ∧ level L b c < c} = Set.Ioi r := by
    ext c
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have hh : 0 < c ∧ level L b c < c := h
      apply lt_of_not_ge
      intro hu
      exact hh.2.not_ge (hu.trans (he.ge.trans (level_anti L hq hb hh.1 hu)))
    exact ⟨hp.trans h,(level_anti L hq hb hp (le_of_lt h)).trans_lt (he.trans_lt h)⟩
  have hc : cut L b = r := by rw [cut,hi,csInf_Ioi]
  rw [hc]
  exact ⟨hr,he⟩

theorem cut_pos : 0 < cut L b := zero_lt_one.trans_le (cut_spec L hq hb).1.1

theorem strict_iff (hc : 0 < c) : level L b c < c ↔ cut L b < c := by
  have he := (cut_spec L hq hb).2
  constructor
  · intro hs
    apply lt_of_not_ge
    intro ht
    exact hs.not_ge (ht.trans (he.ge.trans (level_anti L hq hb hc ht)))
  intro hs
  exact (level_anti L hq hb (cut_pos L hq hb) hs.le).trans_lt (he.trans_lt hs)

theorem weak_iff (hc : 0 < c) : level L b c ≤ c ↔ cut L b ≤ c := by
  have he := (cut_spec L hq hb).2
  constructor
  · intro hs
    apply le_of_not_gt
    intro ht
    exact ht.not_ge (he.ge.trans ((level_anti L hq hb hc ht.le).trans hs))
  intro hs
  exact (level_anti L hq hb (cut_pos L hq hb) hs).trans (he.le.trans hs)

theorem bounds :
    b+qreal L ≤ boundary L b ∧
    boundary L b < b+qreal L/2*(1+Real.sqrt (1+4*b)) := by
  obtain ⟨hh,he⟩ := cut_spec L hq hb
  have hi := (level_bounds L hq hb (cut_pos L hq hb)).2
  rw [he] at hi
  have hv : 2*cut L b-1 < Real.sqrt (1+4*b) := by
    by_contra! hv
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
    rw [Real.sq_sqrt (by positivity)] at hs
    nlinarith only [hi,hs]
  unfold boundary
  have h := qpos L
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hh.1 h.le],
    by linarith only [mul_lt_mul_of_pos_left hv h]⟩

omit hb in
theorem boundary_small :
    Tendsto (boundary L) (𝓝[>] (0:ℝ)) (𝓝 (qreal L)) := by
  have hi : Tendsto (fun b : ℝ => b) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun b => b+qreal L) (𝓝[>] (0:ℝ)) (𝓝 (qreal L)) := by
    simpa only [zero_add] using hi.add_const (qreal L)
  have hu : Tendsto (fun b => b+qreal L*(b+1)) (𝓝[>] (0:ℝ)) (𝓝 (qreal L)) := by
    simpa only [zero_add,mul_one] using hi.add ((hi.add_const 1).const_mul (qreal L))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_mem_nhdsWithin] with b hh
    exact (bounds L hq hh).1
  filter_upwards [eventually_mem_nhdsWithin] with b hh
  exact add_le_add_right (mul_le_mul_of_nonneg_left (cut_spec L hq hh).1.2 (qpos L).le) b

end Astra.Curve
