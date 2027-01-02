module
public import Visibility.MatchedExtension
public import Visibility.RankTrace

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open DegreeTest Matrix
variable {A L : Type*} [Fintype A] [Fintype L]
    {M : SBM L} {P : Mother A} {π : L → A}

def rootMark (P : Mother A) (w : ℕ → ℝ) (a : A) := poissonAverage w (P.rate a)
def leading (P : Mother A) (w : ℕ → ℝ) :=
  P.prior.expect (fun a => P.w a^2*rootMark P w a)

def fundamental (P : Mother A) (M : SBM L) (π : L → A) (w : ℕ → ℝ) :=
  outer (fun i => tiltMass M w i * P.w (π i)) (P.w ∘ π)

def residual (P : Mother A) (M : SBM L) (π : L → A) (w : ℕ → ℝ) :=
  transition M w - fundamental P M π w

theorem residual_entry (P : Mother A) (M : SBM L) (π : L → A) (w : ℕ → ℝ) (i j : L) :
    residual P M π w i j = tiltMass M w i * (M.kernel i j - P.w (π i)*P.w (π j)) := by
  simp only [residual,transition,fundamental,outer,Matrix.sub_apply,of_apply,Function.comp_apply]
  ring

theorem Extension.mass (h : Extension P M π) (w : ℕ → ℝ) :
    ∑ i, tiltMass M w i * P.w (π i) * P.w (π i) = leading P w := by
  rw [leading,← h.push,expect]
  apply Finset.sum_congr rfl
  intro i _
  rw [tiltMass,h.mark,rootMark]
  ring

theorem Extension.weighted_row (h : Extension P M π) (w : ℕ → ℝ) (i : L) :
    ∑ j, M.kernel i j * (tiltMass M w j * P.w (π j)) = P.w (π i)*leading P w := by
  let f := fun a => P.w a*rootMark P w a
  have he := h.row i f
  apply Eq.trans _ (he.trans _)
  · apply Finset.sum_congr rfl
    intro j _
    rw [tiltMass,h.mark]
    unfold f rootMark
    ring
  exact congrArg _ (P.prior.expect_congr fun a => by unfold f;ring)

theorem Extension.stationary (h : Extension P M π) (w : ℕ → ℝ) (i : L) :
    ∑ j, P.w (π j)*transition M w j i = P.w (π i)*leading P w := by
  apply Eq.trans _ (h.weighted_row w i)
  apply Finset.sum_congr rfl
  intro j _
  rw [transition,of_apply,M.symmetric j i]
  ring

theorem Extension.centered (h : Extension P M π) (w : ℕ → ℝ) (i : L) :
    ∑ j, (M.kernel i j-P.w (π i)*P.w (π j))*(tiltMass M w j * P.w (π j)) = 0 := by
  rw [show (fun j => (M.kernel i j-P.w (π i)*P.w (π j))*(tiltMass M w j * P.w (π j))) =
      (fun j => M.kernel i j*(tiltMass M w j*P.w (π j)) -
        P.w (π i)*(tiltMass M w j * P.w (π j) * P.w (π j))) from funext fun _ => by ring]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,h.weighted_row,h.mass,sub_self]

end Weighted
end Visibility
