module
public import Visibility.MarkRecoil

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

def pointBudget (t b : ℝ) (a : L) (Q : FiniteLaw (Labels n L)) :=
  (M.prior.weight a*exp t)^2 * (listScale t b/n+M.quadraticCost t a Q)

def postBudget (t b : ℝ) (Q : FiniteLaw (Labels n L)) := ∑ a, pointBudget M t b a Q

def shiftCoord (l : L) (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :=
  (uniform (Fin n)).expect fun i => recoil Q (indic (labelsAt n i) l) P ^ 2

def updateCost (l : L) (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :=
  condition (W.atLabel 0).kernel (shiftCoord l Q) P

theorem sum_risk (sm : Small (t/n) b) (ht : 0 ≤ t) (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a)
    (Q : FiniteLaw (Labels n L)) (k : ℕ) (l : L) :
    ρ*exp (-(t*b))*d^k * ((positions n k).expect fun z =>
      M.listMass t Q z * W.updateCost l Q (M.after t Q (neighbors z))) ≤
    ∑ a, (2*M.tagSquare t a l k Q + M.squareGap t a k Q) := by
  have h (z : Fin k → Fin n) (i : Fin n) :=
    W.mark_risk M sm ht hd hp hw hρ Q z (g := indic (labelsAt n i) l)
      (fun x => by unfold indic; split <;> simp)
  have he := expect_mono (positions n k) fun z => expect_mono (uniform (Fin n)) (h z)
  have hu (P : FiniteLaw (Labels (n+1) L)) : W.updateCost l Q P =
      (uniform (Fin n)).expect fun i => W.markRisk Q (indic (labelsAt n i) l) P := by
    unfold updateCost condition shiftCoord
    rw [swap_expect]
    rfl
  simp only [starCost,expect_fintype_sum,expect_mul_left,expect_const,expect_add] at he
  simp only [hu]
  exact he

theorem tag_risk (sm : Small (t/n) b) (hb : 1 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) (k : ℕ) (a l : L) :
    2*M.tagSquare t a l k Q + M.squareGap t a k Q ≤
      (16*b^2+4)*pointBudget M t b a Q*(4*b^2)^k := by
  apply (add_le_add (mul_le_mul_of_nonneg_left (M.inject_square sm hb hu a l k Q) two_pos.le)
    (M.joint_square sm hu a k Q)).trans_eq
  unfold pointBudget
  ring

def coordScale (t b d ρ : ℝ) :=
  exp (-t)*exp (t*d⁻¹*(4*b^2)) * ((ρ*exp (-(t*b)))⁻¹ * (16*b^2+4))

theorem coord_bound (sm : Small (t/n) b) (ht : 0 ≤ t) (hb : 1 ≤ b)
    (hd : 0 < d) (hp : 0 < ρ) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (Q : FiniteLaw (Labels n L)) (l : L) :
    W.receive M t (shiftCoord l Q) Q ≤ coordScale t b d ρ * postBudget M t b Q := by
  have hu (a i) := (hw a i).2
  let R := (ρ*exp (-(t*b)))⁻¹ * (16*b^2+4) * postBudget M t b Q
  have he := M.exact_birth sm hu Q fun y => W.updateCost l Q (M.after t Q y)
  change (M.birth t Q).expect (fun y => W.updateCost l Q (M.after t Q y)) ≤ _
  rw [coordScale,mul_assoc (_ * exp _)]
  apply le_of_tendsto_of_tendsto he (quadratic_majorant t b d⁻¹ R)
  apply Eventually.of_forall
  intro s
  apply Finset.sum_le_sum
  intro j _
  rw [mul_assoc (pois t j)]
  apply mul_le_mul_of_nonneg_left _ (pois_nonneg ht _)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ρ*exp (-(t*b))*d^j)).mp
  apply (W.sum_risk M sm ht hd hp hw hρ Q j l).trans
  apply (Finset.sum_le_sum fun a _ => tag_risk M sm hb hu Q j a l).trans_eq
  rw [← Finset.sum_mul,← Finset.mul_sum,inv_pow]
  unfold R postBudget
  field_simp

end Side
end Visibility
