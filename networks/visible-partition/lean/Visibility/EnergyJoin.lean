module
public import Visibility.JoinMinor

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}


abbrev CrossIndex (L : Type*) := (L × L) × (L × L)

def contribution (p : Children L k) (z : Msg L) (q : Children L j) (i : L × L)
    (a : CrossIndex L) :=
  covariance M p i a.1 a.2 * (covariance M q i a.1 a.2 * (middle z a.1 * middle z a.2))

theorem contribution_sum (p : Children L k) (z : Msg L) (q : Children L j) (i : L × L) :
    (∑ a, contribution M p z q i a) =
      (2 * minor M (join p z q) i i)^2 / (total M p * total M q)^3 := by
  rw [minor_join,sq,Finset.sum_mul_sum,Finset.sum_div,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  simp only [contribution,covariance,mul_pow]
  ring

theorem energy_join (p : Children L k) (z : Msg L) (q : Children L j) (i : L × L) :
    (∑ a, contribution M p z q i a) ≤ 4 * energy M (join p z q) i i := by
  rw [contribution_sum]
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (total_pos M (join p z q)) 3)
    (pow_le_pow_left₀ (total_pos M _).le (total_join M p z q) 3)).trans_eq
  rw [energy,mul_pow]
  ring

theorem middle_nonneg (z : Msg L) (a : L × L) : 0 ≤ middle z a :=
  mul_nonneg (z.property.1 _) (z.property.1 _)

theorem middle_cont (a : L × L) : Continuous (fun z : Msg L => middle z a) :=
  (coord_cont _).mul (coord_cont _)

end Walk
end Visibility
