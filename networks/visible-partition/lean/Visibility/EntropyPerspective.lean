module
public import Visibility.ClockSeparation
public import Visibility.StarCompression

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open Astra.Binary
variable {x y : Msg L → ℝ}


def entropyPerspective (ax : Form x) (ay : Form y) (hx : ∀ u, 0 < x u)
    (hy : ∀ u, 0 < y u) : C(Msg L,ℝ) :=
  ⟨fun u => y u * Λ (x u/y u), by
    have he := ax.cont.div ay.cont (fun u => (hy u).ne')
    have hl := he.log (fun u => (div_pos (hx u) (hy u)).ne')
    exact ay.cont.mul (((he.mul hl).sub he).add continuous_const)⟩

theorem entropy_perspective_expansion (ax : Form x) (ay : Form y)
    (hx : ∀ u, 0 < x u) (hy : ∀ u, 0 < y u) :
    Expansion (entropyPerspective ax ay hx hy)
      (fun z u => excessCost (x u) (y u) (x z/y z)) := by
  refine ⟨fun z => sub_eq_zero.mpr (kl_touch (hx z) (hy z)).symm,?_⟩
  intro z
  obtain ⟨c,hc⟩ := ax.combo ay (log (x z/y z)) (1-x z/y z)
  refine ⟨c,fun u => ?_⟩
  rw [← hc,excessCost,Λ_remainder (hx u) (hy u)]
  exact (add_sub_cancel _ _).symm

theorem excess_upper {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    excessCost a b r ≤ (a-r*b)^2/(r*b) := by
  rw [excess_eq ha hb hr]
  apply (mul_le_mul_of_nonneg_left (Λ_upper (div_pos ha (mul_pos hr hb))) (mul_pos hr hb).le).trans
  exact le_of_eq (by field_simp)

theorem perspective_upper {D : Dual L} (hp : Positive D) (ax : Form x) (ay : Form y)
    (hx : ∀ u, 0 < x u) (hy : ∀ u, 0 < y u) {K : ℝ} (hl : ∀ z u,
      (x u-x z/y z*y u)^2/(x z/y z*y u) ≤ K*projRem M z u) :
    |D (entropyPerspective ax ay hx hy)| ≤ K*D (perspective M) := by
  have he := entropy_perspective_expansion ax ay hx hy
  have hn := he.support (fun z u =>
    sub_nonneg.mpr (kl_support (hx u) (hy u) (div_pos (hx z) (hy z))))
  rw [abs_of_nonneg (hp _ hn),← smul_eq_mul,← map_smul]
  apply he.compare ((projective_expansion M).scale K) hp
  exact fun z u => (excess_upper (hx u) (hy u) (div_pos (hx z) (hy z))).trans (hl z u)

end Ordered
end Visibility
