module
public import Visibility.AffineForms

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}


open Astra.Binary

def excessCost (x y r : ℝ) := remainder Λ log x y - (log r*x + (1-r)*y)

theorem excess_eq {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    excessCost x y r = r*y*Λ (x/(r*y)) := by
  simp only [excessCost,remainder,Λ,log_div hx.ne' (mul_pos hr hy).ne',log_mul hr.ne' hy.ne']
  field_simp
  ring

theorem excess_lower {x y r K : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (h : x/y ≤ K) (hk : r ≤ K) :
    (x-r*y)^2/y ≤ 6*K*excessCost x y r := by
  have hK := hr.trans_le hk
  have hv := div_pos hx (mul_pos hr hy)
  have hu : x/(r*y) ≤ 2*(K/r) := by
    rw [mul_comm r,← div_div]
    exact (div_le_div_of_nonneg_right h hr.le).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)
  have he : r*(4*(K/r)+2) ≤ 6*K := by
    rw [mul_add,mul_left_comm r 4,mul_div_cancel₀ _ hr.ne']
    linarith
  have ha := mul_le_mul_of_nonneg_left (Λ_lower hv hu) (mul_pos hr (mul_pos hr hy)).le
  rw [excess_eq hx hy hr]
  calc
    _ = r*(r*y)*(x/(r*y)-1)^2 := by field_simp
    _ ≤ _ := ha
    _ = (r*(4*(K/r)+2))*(r*y*Λ (x/(r*y))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (mul_nonneg (mul_pos hr hy).le (Λ_nonneg hv))

variable (M : SBM L)

def markRem (x y : Msg L) : C(Msg L,ℝ) := ⟨M.rem x y,(M.rem_supported x y).1⟩

theorem mark_expansion (x y : Msg L) :
    Expansion (markRem M x y)
      (fun z u => excessCost (M.link y u) (M.link x u) (M.link y z/M.link x z)) := by
  refine ⟨fun z => sub_eq_zero.mpr (kl_touch (M.link_pos y z) (M.link_pos x z)).symm,?_⟩
  intro z
  let r := M.link y z/M.link x z
  obtain ⟨c,hc⟩ := (Form.link M y).combo (Form.link M x) (log r) (1-r)
  refine ⟨c,fun u => ?_⟩
  rw [← hc]
  change M.rem x y u = _ + (M.rem x y u - _)
  exact (add_sub_cancel _ _).symm

theorem relative_lower {D : Dual L} (hp : Positive D) (x y : Msg L) (a : ℝ)
    {K : ℝ} (h : ∀ u, M.link y u/M.link x u ≤ K) :
    D (quadratic ((Form.link M y).subtract (Form.link M x) a)
      (Form.link M x) (M.link_pos x)) ≤
      6*K*D (markRem M x y) := by
  rw [← smul_eq_mul,← map_smul]
  apply (square_expansion _ _ _).compare ((mark_expansion M x y).scale (6*K)) hp
  intro z u
  have he : M.link y u-a*M.link x u -
      (M.link y z-a*M.link x z)/M.link x z*M.link x u =
      M.link y u - M.link y z/M.link x z*M.link x u := by
    have := M.link_pos x z
    field_simp
    ring
  dsimp only [squareRem]
  rw [he]
  exact excess_lower (M.link_pos y u) (M.link_pos x u)
    (div_pos (M.link_pos y z) (M.link_pos x z)) (h u) (h z)

end Ordered
end Visibility
