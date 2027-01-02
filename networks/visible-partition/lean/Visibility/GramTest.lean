module
public import Visibility.GramDirection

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


def projectTest (x : Msg L) (k : L → ℝ) :=
  quadratic (dot_form M w k) (Form.link (gram M hw) x) ((gram M hw).link_pos x)

def projectRem (x : Msg L) (k : L → ℝ) :=
  squareRem (fun u => dot w k (vec M u)) ((gram M hw).link x)

theorem project_expansion (x : Msg L) (k : L → ℝ) :
    Expansion (projectTest M hw x k) (projectRem M hw x k) :=
  square_expansion _ _ _

theorem project_nonneg (x : Msg L) (k : L → ℝ) (z u : Msg L) :
    0 ≤ projectRem M hw x k z u :=
  square_rem_pos _ ((gram M hw).link_pos x) _ _

def coefficient (w : L → ℝ) (x : Msg L) (k : L → ℝ)
    (z u : Msg L) (h : L → ℝ) :=
  mass M u * angle M w x k z h ^ 2 / dot w (vec M x) (vec M u)

include hw in
theorem coefficient_pos (z u : Msg L) (h : Direction L) :
    0 < coefficient M w z h.val z u h.val := by
  rw [coefficient,← gram_link M hw]
  exact div_pos (mul_pos (mass_pos M _) (sq_pos_of_pos (angle_pos M hw z h)))
    ((gram M hw).link_pos _ _)

include hw in
theorem coefficient_nonneg (x : Msg L) (k : L → ℝ) (z u : Msg L) (h : L → ℝ) :
    0 ≤ coefficient M w x k z u h := by
  rw [coefficient,← gram_link M hw]
  exact div_nonneg (mul_nonneg (mass_pos M _).le (sq_nonneg _))
    ((gram M hw).link_pos _ _).le

theorem project_identity (x : Msg L) (k : L → ℝ) {z u : Msg L} (hp : 0 < projRem M z u) :
    projRem M z u*coefficient M w x k z u (direction M hp).val =
      projectRem M hw x k z u := by
  rw [projectRem,squareRem,gram_link,gram_link,angle_expand M hw x k hp,
    projRem,coefficient]
  have := mass_pos M u
  rw [mul_pow,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ this.ne']

theorem project_scale {z u : Msg L} (hp : 0 < projRem M z u) :
    quadratic ((Form.link (gram M hw) u).subtract (Form.link (gram M hw) z)
      (mass M u/mass M z)) (Form.link (gram M hw) z) ((gram M hw).link_pos z) =
    gapSize M z u^2 • projectTest M hw z (direction M hp).val := by
  ext v
  change ((gram M hw).link u v - mass M u/mass M z*(gram M hw).link z v)^2/
    (gram M hw).link z v = gapSize M z u ^ 2 *
      (dot w (direction M hp).val (vec M v) ^ 2/(gram M hw).link z v)
  rw [gram_link M hw u v,gram_link M hw z v,dot_comm w (vec M u),
    dot_decompose M w (vec M v) hp,dot_comm w (vec M v) (vec M z),add_sub_cancel_left,
    dot_comm w (vec M v) (direction M hp).val,mul_pow,mul_div_assoc]

end Ordered
end Visibility
