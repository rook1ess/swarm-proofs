module
public import Visibility.MarkedStar

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

def recoil (Q : FiniteLaw (Labels n L)) (g : Labels n L → ℝ)
    (P : FiniteLaw (Labels (n+1) L)) :=
  P.expect (fun x => g (remaining x)) - Q.expect g

def influence (t : ℝ) (a : L) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n)
    (g : Labels n L → ℝ) :=
  Q.expect (fun x => (g x-Q.expect g)*M.listWeight t a x z)

def markRisk (Q : FiniteLaw (Labels n L)) (g : Labels n L → ℝ)
    (P : FiniteLaw (Labels (n+1) L)) :=
  condition (W.atLabel 0).kernel (fun R => recoil Q g R ^ 2) P

omit [DecidableEq L] [NeZero n] in
theorem recoil_le (Q : FiniteLaw (Labels n L)) {g : Labels n L → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (P : FiniteLaw (Labels (n+1) L)) :
    |recoil Q g P| ≤ 1 := by
  have h := Weighted.bounded_mean Q hg
  have h' := Weighted.bounded_mean P (fun x => hg (remaining x))
  unfold recoil
  exact abs_le.mpr ⟨by linarith [h.2,h'.1],by linarith [h.1,h'.2]⟩

omit [DecidableEq L] [NeZero n] in
theorem recoil_weight (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) (g : Labels n L → ℝ) (y : Y) :
    let P := M.after t Q (neighbors z)
    M.listMass t Q z * (W.markDist P).weight y * recoil Q g (W.markedPost P y) =
      ∑ a, (W.kernel a).weight y * influence M t a Q z g := by
  intro P
  have h := W.marked_mass M sm hu Q z y (fun x => g x-Q.expect g)
  simp only [expect_sub,expect_const] at h
  exact h

def starCost (t : ℝ) (a : L) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n)
    (g : Labels n L → ℝ) :=
  2*influence M t a Q z g ^ 2 + (M.listed t a Q z-M.star t a (kids Q z))^2

omit [NeZero n] in
theorem mark_risk (sm : Small (t/n) b) (ht : 0 ≤ t) (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a)
    (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) {g : Labels n L → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    ρ*exp (-(t*b))*d^k *
      (M.listMass t Q z * W.markRisk Q g (M.after t Q (neighbors z))) ≤
      ∑ a, starCost M t a Q z g := by
  let P := M.after t Q (neighbors z)
  have hu (a i) := (hw a i).2
  exact W.integrate_square (z := fun y => recoil Q g (W.markedPost P y))
    (p := W.markDist P) (by positivity : 0 ≤ ρ*exp (-(t*b))*d^k)
    (fun a => star_floor M ht hd hw hρ a (kids Q z)) (fun _ => recoil_le Q hg _)
    (W.marked_factor M sm hu Q z) (W.recoil_weight M sm hu Q z g)

end Side
end Visibility
