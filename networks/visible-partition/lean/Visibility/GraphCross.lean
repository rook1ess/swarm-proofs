module
public import Visibility.MassSum
public import Visibility.Model

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Quadrature
variable {n m : ℕ} {Y : Type*} [Fintype Y]
    {P : FiniteLaw Y} {w : Y → Fin n → ℝ} {a b c : ℝ}
    {W : ℕ → Profile n → ℝ} {r s : Rates n}

def weightedCross (W : ℕ → Profile n → ℝ) (a b : ℝ) (r s : Rates n) (g : Graph n) :=
  W (count g) (degrees g) *
    (spinFactor a (r (degrees g)) g * spinFactor b (s (degrees g)) g)

theorem fixed_cross (hr : ∀ d i, active (r d i)) (hs : ∀ d i, active (s d i))
    (ha : 2*a ∈ Set.Ico (0:ℝ) 1) (hb : 2*b ∈ Set.Ico (0:ℝ) 1) (hc : c ∈ Set.Ico (0:ℝ) 1)
    (hw : ∀ d, 0 ≤ W m d) (hbnd : ∀ d, W m d ≤ baseMass P w m d)
    (he : ∀ d, ∑ i, d i = 2*m → 0 < W m d →
      0 < m ∧ a*b*overlap d (r d) (s d) ≤ 2*m*c) :
    (∑ g : Fixed n m, weightedCross W a b r s g.val) ≤ countMass P w m * geomBound a b c := by
  by_cases hm : 0 < m
  · have h₁ := graph_wick hm hr hs ha hb hc hw (fun d h h' => (he d h h').2)
    have h₂ : (∑ x : Ends n m, W m (histogram x)) ≤ multiplicity m * countMass P w m :=
      (Finset.sum_le_sum fun x _ => hbnd (histogram x)).trans_eq (mass_sum P w m)
    apply (mul_le_mul_iff_right₀ (multiplicity_pos m)).mp
    rw [← mul_assoc]
    refine le_trans ?_ (h₁.trans (mul_le_mul_of_nonneg_right h₂ (geom_pos ha hb hc).le))
    exact le_of_eq (congrArg (fun t => multiplicity m*t) (Finset.sum_congr rfl fun g _ => by
      rw [weightedCross,g.property]))
  refine le_trans ?_ (mul_nonneg (count_pos P w m) (geom_pos ha hb hc).le)
  apply Finset.sum_nonpos
  intro g _
  have hh := degree_sum g.val
  rw [g.property] at hh
  have hz := (hw (degrees g.val)).antisymm (le_of_not_gt (fun h => hm (he _ hh h).1))
  rw [weightedCross,g.property,← hz,zero_mul]

theorem total_wick (hr : ∀ d i, active (r d i)) (hs : ∀ d i, active (s d i))
    (ha : 2*a ∈ Set.Ico (0:ℝ) 1) (hb : 2*b ∈ Set.Ico (0:ℝ) 1) (hc : c ∈ Set.Ico (0:ℝ) 1)
    (hw : ∀ m d, 0 ≤ W m d) (hbnd : ∀ m d, W m d ≤ baseMass P w m d)
    (he : ∀ m d, ∑ i, d i = 2*m → 0 < W m d →
      0 < m ∧ a*b*overlap d (r d) (s d) ≤ 2*m*c) :
    ∑ g, weightedCross W a b r s g ≤ geomBound a b c := by
  rw [graph_by_count]
  apply (Finset.sum_le_sum fun m _ =>
    fixed_cross hr hs ha hb hc (hw m) (hbnd m) (he m)).trans
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (geom_pos ha hb hc).le (count_sum P w _)

end Listing
end Visibility
