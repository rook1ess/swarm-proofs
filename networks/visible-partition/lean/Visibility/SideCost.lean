module
public import Visibility.Fusion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real
namespace Side
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y)

def cost (u : Msg L) := Pin.KL (W.prob u) W.base

def ratio (y : Y) (u : Msg L) := W.weight y u / W.base.weight y

theorem ratio_pos (y : Y) (u : Msg L) : 0 < W.ratio y u :=
  div_pos (W.weight_pos y u) (W.full y)

theorem ratio_cont (y : Y) : Continuous (W.ratio y) := (W.weight_cont y).div_const _

theorem cost_formula (u : Msg L) : W.cost u =
    ∑ y, W.weight y u * log (W.ratio y u) := rfl

theorem cost_cont : Continuous W.cost := by
  rw [funext W.cost_formula]
  exact continuous_finsetSum _ fun y _ =>
    (W.weight_cont y).mul ((W.ratio_cont y).log fun u => (W.ratio_pos y u).ne')

theorem cost_nonneg (u : Msg L) : 0 ≤ W.cost u :=
  Pin.kl_nonneg (q := W.prob u) (fun y => W.weight_pos y u) W.full

theorem cost_join (u : Msg L) {x : ℝ} (hx : 0 < x) :
    W.base.expect (fun y => Λ (x * W.ratio y u)) = Λ x + x*W.cost u := by
  have he (y) : W.base.weight y * Λ (x * W.ratio y u) =
      W.weight y u * (x*log x - x) + x*(W.weight y u*log (W.ratio y u)) +
        W.base.weight y := by
    rw [Λ,log_mul hx.ne' (W.ratio_pos _ _).ne']
    have h := W.full y
    unfold ratio
    field_simp
    ring
  rw [expect,cost_formula]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,W.total,W.base.total]
  unfold Λ
  ring

variable (M : SBM L) {k : ℕ} {t : ℝ}

def factor (t : ℝ) (v : Children L k) (y : Y) := M.mass t v * W.ratio y (M.root t v)

def message (t : ℝ) (v : Children L k) (y : Y) := W.posterior y (M.root t v)

theorem factor_pos (t : ℝ) (v : Children L k) (y : Y) : 0 < W.factor M t v y :=
  mul_pos (M.mass_pos _ _) (W.ratio_pos _ _)

theorem factor_joint (y : Y) : Continuous (fun z : ℝ × Children L k => W.factor M z.1 z.2 y) :=
  M.mass_joint.mul ((W.ratio_cont y).comp M.root_joint)

theorem message_joint (y : Y) : Continuous (fun z : ℝ × Children L k => W.message M z.1 z.2 y) :=
  (W.post_cont y).comp M.root_joint

theorem factor_type (t : ℝ) (v : Children L k) (y : Y) (a : L) :
    W.factor M t v y * (W.message M t v y).val a =
      ((W.kernel a).weight y / W.base.weight y) * M.star t a v := by
  rw [factor,message,ratio,mul_assoc,div_mul_eq_mul_div,W.bayes,← M.root_weight]
  ring

theorem factor_sum (t : ℝ) (v : Children L k) (y : Y) :
    W.factor M t v y = ∑ a, ((W.kernel a).weight y / W.base.weight y) * M.star t a v := by
  simp only [← W.factor_type,← Finset.mul_sum,(W.message M t v y).property.2,mul_one]

theorem factor_insert (i : Fin (k+1)) (u : Msg L) (v : Children L k) (y : Y) :
    W.factor M t (insertChild i u v) y = W.factor M t v y * M.link (W.message M t v y) u := by
  rw [W.factor_sum M t (insertChild i u v),SBM.link,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [M.star_insert,← mul_assoc (W.factor M t v y),W.factor_type,mul_assoc]

end Side
end Visibility
