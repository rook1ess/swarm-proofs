module
public import Visibility.EnergyDoubling

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}


/-- A bounded family satisfying the quadratic growth inequality has a bound
depending only on its growth coefficient. -/
theorem growth_bound {I : Type*} (f : I → ℝ) {c C : ℝ} (hc : 0 < c)
    (hf : ∀ i, f i ≤ C) (hd : ∀ i, ∃ j, c * (f i)^2 ≤ 4 * f j) (i : I) :
    f i ≤ 4/c := by
  by_contra! hi
  have hp := (div_pos (by norm_num) hc).trans hi
  let r := f i * c / 4
  have hr : 1 < r := by
    rw [div_lt_iff₀ hc] at hi
    unfold r
    linarith
  have h (n : ℕ) : ∃ j, r^n * f i ≤ f j := by
    induction n with
    | zero => exact ⟨i,by simp⟩
    | succ n ih =>
      obtain ⟨j,hj⟩ := ih
      obtain ⟨m,hm⟩ := hd j
      have hu := (le_mul_of_one_le_left hp.le (one_le_pow₀ hr.le (n := n))).trans hj
      refine ⟨m,?_⟩
      rw [pow_succ',mul_assoc]
      apply (mul_le_mul_of_nonneg_left hj (zero_le_one.trans hr.le)).trans
      have hh := mul_le_mul_of_nonneg_right hu (mul_nonneg hc.le (hp.le.trans hu))
      unfold r
      linarith only [hh,hm]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/f i) hr
  obtain ⟨j,hj⟩ := h n
  exact ((div_lt_iff₀ hp).mp hn).not_ge (hj.trans (hf j))

def Bounded (t : ℝ) (μ : Law L) := ∃ C : ℝ, ∀ (k : ℕ) i a, score M t μ k i a ≤ C

theorem Bounded.uniform (ht : 0 ≤ t) (h : Bounded M t μ) (hd : 0 < d)
    (hm : ∀ a, d ≤ t * bridgeMoment μ a) (k : ℕ) (i a : L × L) :
    score M t μ k i a ≤ 4/d := by
  obtain ⟨C,hC⟩ := h
  let f (z : ℕ × (L × L) × L × L) := score M t μ z.1 z.2.1 z.2.2
  apply growth_bound f hd (fun z => hC z.1 z.2.1 z.2.2) _ (k,i,a)
  intro z
  refine ⟨(z.1+(z.1+1),z.2.1,z.2.1),?_⟩
  exact (mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _)).trans
    (score_doubling M ht μ z.1 z.2.1 z.2.2)

end Walk
end Visibility
