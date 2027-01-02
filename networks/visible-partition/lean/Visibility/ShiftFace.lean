module
public import Visibility.ShiftMean

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {w v : Msg L} {S : Set (Msg L)} {g : L → ℝ}

variable {E : Dual L} {a : L → ℝ}


def Peak (w : Msg L) (g : L → ℝ) (v : Msg L) :=
  ∀ ⦃i⦄, 0 < v.val i → 0 < w.val i ∧ ∀ ⦃j⦄, 0 < w.val j → g j ≤ g i

theorem turn_ratio (w : Msg L) (g : L → ℝ) (i j : L) (n : ℕ) :
    (turn w ((n:ℝ) • g)).val i * w.val j =
    (turn w ((n:ℝ) • g)).val j * w.val i * exp (g i-g j)^n := by
  have h : exp ((n:ℝ) * g i) = exp ((n:ℝ) * g j) * exp (g i-g j)^n := by
    rw [← exp_nat_mul,← exp_add]
    congr 1
    ring
  simp only [turn,Pi.smul_apply,smul_eq_mul,h]
  ring

theorem turn_peak {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hv : Tendsto (fun n => turn w ((φ n:ℝ) • g)) atTop (𝓝 v)) : Peak w g v := by
  intro i hi
  have hl (i : L) := (coord_cont i).continuousAt.tendsto.comp hv
  constructor
  · by_contra! h
    have he := h.antisymm (w.property.1 i)
    have hh : ∀ n, (turn w ((φ n:ℝ) • g)).val i = 0 := by
      intro n
      simp [turn,he]
    exact hi.ne' (tendsto_nhds_unique (hl i) (tendsto_const_nhds.congr' (Eventually.of_forall
      fun n => (hh n).symm)))
  · intro j hj
    by_contra! h
    have h₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (g i-g j)).le
      (exp_lt_one_iff.mpr (sub_neg.mpr h))).comp hφ.tendsto_atTop
    have h₁ := ((hl j).mul_const (w.val i)).mul h₀
    rw [mul_zero] at h₁
    exact (mul_pos hi hj).ne' (tendsto_nhds_unique ((hl i).mul_const (w.val j))
      (h₁.congr' (Eventually.of_forall fun n => (turn_ratio w g i j (φ n)).symm)))

theorem stable_peak (hz : ∀ n : ℕ, StableZero M S E (turn w ((n:ℝ) • g))) :
    ∃ v, StableZero M S E v ∧ Peak w g v := by
  obtain ⟨v,hv,φ,hφ,hl⟩ := (StableZero.closed M S E).isCompact.tendsto_subseq
    (x := fun n : ℕ => turn w ((n:ℝ) • g)) hz
  exact ⟨v,hv,turn_peak hφ hl⟩

end Leaf
end Visibility
