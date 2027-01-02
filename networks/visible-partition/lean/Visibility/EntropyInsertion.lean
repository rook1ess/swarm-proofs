module
public import Visibility.ZeroSlope
public import Visibility.ProbeSlice

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)

variable {K : M.Domain → M.Domain} {V : M.Domain → ℝ} {x y : M.Domain}

variable {d b : ℝ} {D : Law L} {h : L → ℝ}


theorem gap_form (hm : M.HasPrior μ) (hn : M.HasPrior ν) (f : C(Msg L,ℝ)) (hf : Form f) :
    gap ν μ f = 0 := by
  obtain ⟨a,ha⟩ := hf
  rw [gap_eval]
  simp_rw [ha,M.linear_mean hn,M.linear_mean hm,sub_self]

theorem entropy_insert_formula {a c x y : ℝ} (ha : 0 < a) (hc : 0 < c) (hx : 0 < x)
    (he : a*y = c*x) :
    a*Λ y = c*Λ x + (a-c+c*log c*x) - c*(x*log a) := by
  have he' : y = c*x/a := (eq_div_iff ha.ne').mpr ((mul_comm y a).trans he)
  rw [he',Λ,Λ,log_div (mul_pos hc hx).ne' ha.ne',log_mul hc.ne' hx.ne']
  field_simp
  ring

theorem attach_join (w u : Msg L) : ReplicaMetric.Joined M w u (attach M w u) := by
  intro a
  exact mul_div_cancel₀ _ (M.link_pos _ _).ne'

def timesLog (hd : 0 < d) (w u : Msg L) :=
  ∑ i, columnMean M u i • gradient hd (columnMean M w) i

theorem times_log_eval (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (w u v : Msg L) :
    timesLog M hd w u v = M.link u v * log (M.link w v) := by
  have hh := (half_le_self hd.le).trans (range_mean (column_box M hw w) v).1
  rw [column_link] at hh
  simp only [timesLog,ContinuousMap.sum_apply,ContinuousMap.smul_apply,gradient,position,
    ContinuousMap.mul_apply,logarithm,ContinuousMap.coe_mk,max_eq_right hh,smul_eq_mul,
    ← mul_assoc,← Finset.sum_mul,column_link]
  rw [← column_link M u v]
  rfl

theorem times_log_zero (hd : 0 < d) (ho : Below d b μ ν)
    {w : Msg L} (hh : OpenBox d b (columnMean M w))
    (hz : readout μ (columnMean M w) = readout ν (columnMean M w)) (u : Msg L) :
    gap ν μ (timesLog M hd w u) = 0 := by
  simp only [timesLog,map_sum,map_smul,smul_eq_mul,gradient_zero hd ho hh hz,
    mul_zero,Finset.sum_const_zero]

def rowEntropy (u : Msg L) : C(Msg L,ℝ) := ⟨_,M.log_link_cont u⟩

def affineCorrection (w u : Msg L) (c : ℝ) : C(Msg L,ℝ) :=
  ⟨fun v => M.link w v-c+c*log c*M.link u v,
    ((M.link_cont_right w).sub continuous_const).add (continuous_const.mul (M.link_cont_right u))⟩

theorem correction_form (w u : Msg L) (c : ℝ) : Form (affineCorrection M w u c) := by
  have he := ((Form.link M w).subtract (constant_form c) 1).combo (Form.link M u) 1 (c*log c)
  simpa only [one_mul,affineCorrection,ContinuousMap.coe_mk] using he

end Leaf
end Visibility
