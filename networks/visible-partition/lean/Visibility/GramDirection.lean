module
public import Visibility.WeightedGram

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

variable {w : L → ℝ} (hw : ∀ i, 0 < w i)


def angle (w : L → ℝ) (x : Msg L) (k : L → ℝ) (z : Msg L) (h : L → ℝ) :=
  dot w k h - dot w k (vec M z) / dot w (vec M x) (vec M z) * dot w (vec M x) h

theorem dot_decompose (w : L → ℝ) (k : L → ℝ) {z u : Msg L}
    (hp : 0 < projRem M z u) :
    dot w k (vec M u) = mass M u/mass M z * dot w k (vec M z) +
      gapSize M z u * dot w k (direction M hp).val := by
  unfold dot
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold vec
  rw [along_normalized M hp i]
  ring

include hw in
theorem angle_expand (x : Msg L) (k : L → ℝ) {z u : Msg L} (hp : 0 < projRem M z u) :
    dot w k (vec M u) - dot w k (vec M z)/dot w (vec M x) (vec M z) *
      dot w (vec M x) (vec M u) = gapSize M z u * angle M w x k z (direction M hp).val := by
  have hv : 0 < dot w (vec M x) (vec M z) :=
    (gram_link M hw x z) ▸ (gram M hw).link_pos x z
  rw [dot_decompose M w k hp,dot_decompose M w (vec M x) hp,angle]
  field_simp
  ring

include hw in
theorem angle_pos (z : Msg L) (h : Direction L) :
    0 < angle M w z h.val z h.val := by
  let c := dot w h.val (vec M z)/dot w (vec M z) (vec M z)
  let a := vec M z
  have hp : 0 < dot w a a := (gram_link M hw z z) ▸ (gram M hw).link_pos z z
  have he : angle M w z h.val z h.val =
      ∑ i, w i*(h.val i-c*a i)^2 := by
    have he' : angle M w z h.val z h.val =
        dot w h.val h.val-2*c*dot w h.val a+c^2*dot w a a := by
      rw [angle,dot_comm w (vec M z) h.val]
      unfold c a at *
      field_simp
      ring
    rw [he']
    simp only [dot,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  obtain ⟨i,hi⟩ := not_forall.mp (not_proportional M z h c)
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (hw _).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hw _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩

end Ordered
end Visibility
