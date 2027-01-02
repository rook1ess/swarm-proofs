module
public import Visibility.InsertionWeight
public import Visibility.InsertedAverage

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


variable {a b : ℝ}

theorem layer_bound (ht : 0 ≤ t) (hb : ∀ i j, M.kernel i j ≤ b)
    (μ : Law L) (f : C(Msg L,ℝ)) (k : ℕ) :
    layer M W t f μ k ≤ exp t*b^k*‖f‖ := by
  have h := M.test_bound hb ht μ (W.kernelTest f) k
  rw [Real.norm_eq_abs] at h
  obtain ⟨i⟩ := M.inhabited
  have hp := (M.positive i i).trans_le (hb i i)
  exact (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_left (W.test_norm f) (by positivity)))

def Bridge (t b : ℝ) (K : M.Domain → M.Domain) : Prop :=
  ∀ (x y : M.Domain) (f : C(Msg L,ℝ)), (∀ w, 0 ≤ f w) → ∀ a : ℝ, 0 < a →
    t*Star.eval (extra M y.val f) (K x).val ≤
      a⁻¹*Star.eval f (K (onLine M x y (1/2))).val + a*(exp (t*16*b)*‖f‖)

theorem finite_bridge (ht : 0 ≤ t) (hb : ∀ i j, M.kernel i j ≤ b) :
    Bridge M t b (W.operator M ht) := by
  intro x y f hf a ha
  let ρ := onLine M x y (1/2)
  have h₁ := (layer_sum M W ht x.property (extra M y.val f)).mul_left t
  have h₂ := ((layer_sum M W ht ρ.property f).mul_left a⁻¹).add
    ((SBM.majorant_sum t b 16 ‖f‖).mul_left a)
  have hh := (hasSum_nat_add_iff' 1).mpr h₂
  rw [Finset.sum_range_one] at hh
  have h (k : ℕ) := weight_bound ht ha (layer_extra M W hf t x.val y.val k)
    (layer_nonneg M W hf t ρ.val _) (layer_bound M W ht hb ρ.val f _)
  apply (hasSum_le h h₁ hh).trans
  apply sub_le_self
  have hp := pois_nonneg ht 0
  exact add_nonneg
    (mul_nonneg (inv_nonneg.mpr ha.le) (mul_nonneg hp (layer_nonneg M W hf t _ _)))
    (mul_nonneg ha.le (by rw [pow_zero,pow_zero];positivity))

end Leaf
end Visibility
