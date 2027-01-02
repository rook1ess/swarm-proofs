module
public import Visibility.PulseMovement

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable {Z : Type*} [Fintype Z] (H : Side L Z) {s z U : ℝ}

variable {r : ℝ} (hd : 0 < d) (hb : d < b) (hr : 1 < r)
  (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)


universe v

theorem combine_movement {A B C V R N E F : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V) (hR : 0 ≤ R)
    (h₁ : E ≤ B*R) (h₂ : F ≤ C*V)
    (h₃ : N ≤ A*F+4*E+R) :
    N ≤ (A*C+4*B+1)*(V+R) := by
  apply h₃.trans
  have h := mul_le_mul_of_nonneg_left h₂ hA
  linarith only [h,h₁,hV,mul_nonneg (mul_nonneg hA hC) hR,mul_nonneg hB hV]

include hb hr hw

theorem finite_movement [DecidableEq L] (T : ℝ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y),
    ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ {μ ν : Law L}, M.HasPrior μ → M.HasPrior ν → Astra.Refines μ ν →
      radius (gap ν μ) hd b r ≤ K*(t*variation M μ ν +
        (radius (errorMap M W ht ν) hd b r + radius (errorMap M W ht μ) hd b r)) := by
  obtain ⟨S,A,hS,hA,h⟩ := compression.{v} M hd hb hr hw T
  let C := (S.card:ℝ)*exp (T*b)*branchCost d b (Fintype.card L)
  have hbp := hd.trans hb
  have hC : 0 ≤ C := by unfold C branchCost;positivity
  refine ⟨A*C+4*exp (T*2*b)+1,by positivity,?_⟩
  intro Y _ W t ht ht' μ ν hm hn ho
  let x := W.update M ht hn
  let y := W.update M ht hm
  let R := fun σ => radius (errorMap M W ht σ) hd b r
  have hR (σ) : 0 ≤ R σ := radius_nonneg _ hd hb.le hr.le
  have hv := variation_nonneg M ho
  have hsig : signal hd S (gap x y) ≤ C*(t*variation M μ ν) := by
    apply (signal_movement M hd hw W hS ht hm hn ho).trans
    unfold C
    have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht' hbp.le)
    have hc : 0 ≤ branchCost d b (Fintype.card L) := by unfold branchCost;positivity
    calc
      _ ≤ (S.card:ℝ)*(t*(exp (T*b)*(branchCost d b (Fintype.card L)*variation M μ ν))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (mul_nonneg hc hv)) ht)
          (by positivity)
      _ = _ := by ring
  have he : R x + R y ≤ exp (T*2*b)*(R ν+R μ) := by
    have hp := add_le_add (error_step M W hd hb hr hw ht hn) (error_step M W hd hb hr hw ht hm)
    rw [← mul_add] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' two_pos.le) hbp.le))
        (add_nonneg (hR ν) (hR μ)))
  apply combine_movement hA (exp_pos _).le hC (mul_nonneg ht hv)
    (add_nonneg (hR ν) (hR μ)) he hsig
  apply (radius_shift hd hb hr μ ν y x).trans
  have ht'' := h t ht ht' W x y
  change _ ≤ _ + (radius (errorMap M W ht ν) hd b r + radius (errorMap M W ht μ) hd b r)
  rw [error_gap M W ht hn,error_gap M W ht hm]
  exact add_le_add ht'' le_rfl

end Ordered
end Visibility
