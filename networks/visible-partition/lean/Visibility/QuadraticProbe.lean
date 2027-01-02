module
public import Visibility.ProbeAxis

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable [DecidableEq L] (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (D : Dual L) {δ s : ℝ}

def neutralCost (d r q : ℝ) := q^2*(r^2/d^2)

omit [DecidableEq L] in
theorem linear_neutral (u : Msg L) : linearTest (fun _ => 1) u = 1 := by
  simp [linearTest,u.property.2]

omit [DecidableEq L] in
theorem neutral_probe (hd' : d ≤ 1) : entropyTest hd (fun _ : L => 1) = 0 := by
  ext u
  have he : Box d 1 (fun _ : L => 1) := fun _ => ⟨hd',le_rfl⟩
  rw [entropyTest_eval hd he,linear_neutral,Λ]
  simp

omit [DecidableEq L] in
theorem neutral_gradient (hd' : d ≤ 1) (i : L) : gradient hd (fun _ => 1) i = 0 := by
  ext u
  simp [gradient,logarithm,linear_neutral,
    max_eq_right ((half_le_self hd.le).trans hd')]

include hb hr in
theorem gradient_estimate (hδ : 0 ≤ δ) (hl : d ≤ 1-δ) (hu : 1+δ ≤ b) (hg : nearOne δ g)
    (i : L) : |D (gradient hd g i)| ≤
    (Fintype.card L:ℝ)*(δ*((r^2/d^2)*radius D hd b r)) := by
  have he := traverse hδ hg
    (fun w => D (gradient hd w i)) (fun w j => D (raw hd w (word j i)))
    (fun _ j c u hw => gradient_slope D hd j i c u (near_box hl hu hw))
    (fun _ hw j => raw_bound D hd hb hr (near_box hl hu hw) (word j i))
  rw [neutral_gradient hd (by linarith),map_zero,sub_zero] at he
  exact he

include hb hr in
theorem quadratic_probe (hδ : 0 ≤ δ) (hl : d ≤ 1-δ) (hu : 1+δ ≤ b) (hg : nearOne δ g) :
    |D (entropyTest hd g)| ≤ neutralCost d r (Fintype.card L)*δ^2*radius D hd b r := by
  have he := traverse hδ hg
    (fun w => D (entropyTest hd w)) (fun w j => D (gradient hd w j))
    (fun _ j c u hw => probe_slope D hd j c u (near_box hl hu hw))
    (fun _ hw j => gradient_estimate hd hb hr D hδ hl hu hw j)
  rw [neutral_probe hd (by linarith),map_zero,sub_zero] at he
  exact he.trans_eq (by unfold neutralCost;ring)

end ReplicaMetric
end Visibility
