module
public import Visibility.ProbeOrder
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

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


def OpenBox (d b : ℝ) (h : L → ℝ) := ∀ i, h i ∈ Set.Ioo d b

omit [Fintype L] in
theorem OpenBox.close (hh : OpenBox d b h) : Box d b h :=
  fun i => ⟨(hh i).1.le,(hh i).2.le⟩

theorem column_open (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b) (u : Msg L) :
    OpenBox d b (columnMean M u) := by
  obtain ⟨j,hj⟩ := SBM.some_pos u
  intro i
  have h₁ : ∑ a, d*u.val a < ∑ a, M.kernel i a*u.val a :=
    Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_right (hw i a).1.le (u.property.1 _))
      ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_right (hw i j).1 hj⟩
  have h₂ : ∑ a, M.kernel i a*u.val a < ∑ a, b*u.val a :=
    Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_right (hw i a).2.le (u.property.1 _))
      ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_right (hw i j).2 hj⟩
  rw [← Finset.mul_sum,u.property.2,mul_one] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem gradient_zero (hd : 0 < d) (ho : Below d b μ ν) (hh : OpenBox d b h)
    (hz : readout μ h = readout ν h) (i : L) :
    gap ν μ (gradient hd h i) = 0 := by
  classical
  let a := fun z => ReplicaMetric.along h i 1 z
  have ha : a 0 = h := along_zero h i 1
  have he : ∀ᶠ z in 𝓝 (0:ℝ), Box d b (a z) := by
    apply eventually_all.mpr
    intro l
    have hc : Continuous (fun z => a z l) := by unfold a ReplicaMetric.along;fun_prop
    exact hc.continuousAt.eventually (mem_of_superset
      (isOpen_Ioo.mem_nhds (show a 0 l ∈ Set.Ioo d b by rw [ha];exact hh l))
      Set.Ioo_subset_Icc_self)
  let F := fun z => gap ν μ (entropyTest hd (a z))
  have hv (z) (hg : Box d b (a z)) : F z = readout ν (a z)-readout μ (a z) := by
    unfold F
    rw [gap,sub_apply,
      readout_apply hd hg,readout_apply hd hg]
  have h₀ : F 0 = 0 := by rw [hv _ he.self_of_nhds,ha,hz,sub_self]
  have hmin : IsLocalMin F 0 := by
    filter_upwards [he] with z hzg
    rw [h₀,hv z hzg]
    exact sub_nonneg.mpr (ho _ hzg)
  have hd' : HasDerivAt F (1*gap ν μ (gradient hd (a 0) i)) 0 :=
    probe_slope _ hd i 1 0 he.self_of_nhds
  rw [ha,one_mul] at hd'
  exact hmin.hasDerivAt_eq_zero hd'

end Leaf
end Visibility
