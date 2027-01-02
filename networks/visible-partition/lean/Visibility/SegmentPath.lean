module
public import Visibility.KernelSegment

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Astra.Binary
namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M N : SBM L) (π : Grouping L C) {n : ℕ} {s t r d b : ℝ}

def schedule (t r s : ℝ) := r-(r-t)*s

def speed (t r s : ℝ) := (r-t)/schedule t r s

theorem schedule_range (hr : t < r) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    schedule t r s ∈ Set.Icc t r := by
  unfold schedule
  constructor <;> nlinarith [hs.1,hs.2]

theorem schedule_pos (ht : 0 < t) (hr : t < r) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < schedule t r s := ht.trans_le (schedule_range hr hs).1

theorem speed_pos (ht : 0 < t) (hr : t < r) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < speed t r s := div_pos (sub_pos.mpr hr) (schedule_pos ht hr hs)

def firstPath (t r : ℝ) (n : ℕ) (s : ℝ) (x : Labels n L) (e : Edge n) :=
  schedule t r s * M.segmentKernel N s (x e.val.1) (x e.val.2)

def secondPath (t r : ℝ) (n : ℕ) (s : ℝ) (x : Labels n L) (e : Edge n) :=
  schedule t r s * N.weights n x e

def difference (a j : L) := M.kernel a j-N.kernel a j

def perturbation (t r : ℝ) (n : ℕ) (s : ℝ) (x : Labels n L) (e : Edge n) :=
  schedule t r s * M.difference N (x e.val.1) (x e.val.2)

theorem schedule_deriv (t r s : ℝ) :
    HasDerivAt (schedule t r) (-(r-t)) s := by
  change HasDerivAt (fun z : ℝ => r-(r-t)*z) _ _
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (r-t)).const_sub r

theorem first_deriv (ht : 0 < t) (hr : t < r) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (x : Labels n L) (e : Edge n) :
    HasDerivAt (fun z => M.firstPath N t r n z x e)
      (-speed t r s*M.firstPath N t r n s x e + M.perturbation N t r n s x e) s := by
  have hp := schedule_pos ht hr hs
  let a := x e.val.1
  let j := x e.val.2
  have hg : HasDerivAt (fun z => M.segmentKernel N z a j) (M.difference N a j) s := by
    simpa [segmentKernel,difference] using
      ((hasDerivAt_id' s).mul_const (M.difference N a j)).const_add (N.kernel a j)
  convert (schedule_deriv t r s).mul hg using 1 <;> try rfl
  dsimp only [firstPath,speed,perturbation,a,j]
  field_simp

theorem second_deriv (ht : 0 < t) (hr : t < r) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (x : Labels n L) (e : Edge n) :
    HasDerivAt (fun z => N.secondPath t r n z x e)
      (-speed t r s*N.secondPath t r n s x e) s := by
  have hp := schedule_pos ht hr hs
  convert (schedule_deriv t r s).mul_const (N.weights n x e) using 1 <;> try rfl
  dsimp only [secondPath,speed]
  field_simp

theorem first_obs (hs : s ∈ Set.Icc (0:ℝ) 1) (t r : ℝ) (n : ℕ) :
    obsLaw (M.iid n) (M.firstPath N t r n s) (1/n) =
      (M.segment N hs).law n (schedule t r s) := by
  rw [Model.law,← scaled_channel]
  rfl

theorem second_obs (t r s : ℝ) (n : ℕ) :
    obsLaw (N.iid n) (N.secondPath t r n s) (1/n) = N.law n (schedule t r s) := by
  rw [Model.law,← scaled_channel]
  rfl

theorem perturbation_cost (hs : s ∈ Set.Icc (0:ℝ) 1) (t r : ℝ) (n : ℕ) :
    Drift.cost (M.iid n) (M.firstPath N t r n s) (M.perturbation N t r n s) (1/n) =
    schedule t r s ^ 2 * (M.segment N hs).pairPower (schedule t r s) n (M.difference N) := by
  unfold perturbation
  rw [Drift.cost_scale,← scaled_cost]
  rfl

end SBM
end Visibility
