module
public import Visibility.EntropyUpper

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

/-- A finite positive single-vertex observation, replicated independently
over the vertices. The baseline is part of the observation model. -/
structure Side (L Y : Type*) [Fintype Y] where
  kernel : L → FiniteLaw Y
  base : FiniteLaw Y
  positive : ∀ a y, 0 < (kernel a).weight y
  full : ∀ y, 0 < base.weight y

namespace Side
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y)

def weight (y : Y) (u : Msg L) := linearTest (fun a => (W.kernel a).weight y) u

theorem weight_cont (y : Y) : Continuous (W.weight y) := linear_cont _

theorem weight_pos (y : Y) (u : Msg L) : 0 < W.weight y u := by
  obtain ⟨a,ha⟩ := SBM.some_pos u
  exact Finset.sum_pos' (fun i _ => mul_nonneg (W.positive _ _).le (u.property.1 i))
    ⟨a,Finset.mem_univ _,mul_pos (W.positive _ _) ha⟩

theorem total (u : Msg L) : ∑ y, W.weight y u = 1 := by
  unfold weight linearTest
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,FiniteLaw.total,one_mul,u.property.2]

def prob (u : Msg L) : FiniteLaw Y :=
  ⟨fun y => W.weight y u,fun _ => (W.weight_pos _ _).le,W.total u⟩

def posterior (y : Y) (u : Msg L) : Msg L :=
  ⟨fun a => (W.kernel a).weight y * u.val a / W.weight y u,
    fun a => div_nonneg (mul_nonneg (W.positive _ _).le (u.property.1 a)) (W.weight_pos _ _).le,by
      rw [← Finset.sum_div]; exact div_self (W.weight_pos _ _).ne'⟩

theorem post_cont (y : Y) : Continuous (W.posterior y) :=
  Continuous.subtype_mk (continuous_pi fun a => (continuous_const.mul (coord_cont a)).div
    (W.weight_cont y) (fun u => (W.weight_pos y u).ne')) _

theorem bayes (y : Y) (u : Msg L) (a : L) :
    W.weight y u * (W.posterior y u).val a = (W.kernel a).weight y * u.val a :=
  mul_div_cancel₀ _ (W.weight_pos _ _).ne'

def test (f : Msg L → ℝ) (u : Msg L) := ∑ y, W.weight y u * f (W.posterior y u)

theorem test_cont {f : Msg L → ℝ} (hf : Continuous f) : Continuous (W.test f) :=
  continuous_finsetSum _ fun y _ => (W.weight_cont y).mul (hf.comp (W.post_cont y))

theorem linear (c : Y → L → ℝ) (u : Msg L) :
    linearTest (fun a => ∑ y, (W.kernel a).weight y * c y a) u =
    ∑ y, W.weight y u * linearTest (c y) (W.posterior y u) := by
  unfold linearTest
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by
    rw [mul_left_comm (W.weight y u),W.bayes]; ring

theorem test_linear (c : L → ℝ) : W.test (linearTest c) = linearTest c := by
  funext u
  have h := W.linear (fun _ => c) u
  simp only [← Finset.sum_mul,FiniteLaw.total,one_mul] at h
  exact h.symm

theorem test_coord (a : L) (u : Msg L) :
    W.test (fun v => v.val a) u = u.val a := by
  simp only [test,bayes,← Finset.sum_mul,FiniteLaw.total,one_mul]

theorem preserves {f : Msg L → ℝ} (hf : Supported f) : Supported (W.test f) := by
  refine ⟨W.test_cont hf.1,fun u => ?_⟩
  choose c he hl using fun y => hf.2 (W.posterior y u)
  refine ⟨fun a => ∑ y, (W.kernel a).weight y * c y a,?_,?_⟩
  · rw [W.linear]
    simp only [he,test]
  · intro v
    rw [W.linear]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hl y _) (W.weight_pos _ _).le

theorem improves {f : Msg L → ℝ} (hf : Supported f) (u : Msg L) : f u ≤ W.test f u := by
  obtain ⟨c,he,hl⟩ := hf.2 u
  rw [← he,← W.test_linear]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hl _) (W.weight_pos _ _).le

end Side
end Visibility
