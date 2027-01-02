module
public import Visibility.CavityCoefficient

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

variable {D : ℝ}

def rootUnit (q : ℕ) (t b : ℝ) :=
  exp (-t)*exp (t*(4*b^2)) *
    ((1+2*(1+2*(1:ℝ)))^2*(4*q))

def moveUnit (t b : ℝ) :=
  resSize t b 1 * (1+2*testMove t b 1 (1+2*1))

def residualUnit (t b d ρ : ℝ) :=
  let A := cavityCap M t b ρ 1 1
  moveUnit t b * (2+√(((Fintype.card L:ℝ)^2*coordScale t b d ρ)*A)) +
    resSize t b 1 * √(rootUnit (Fintype.card L) t b * A)

def shiftUnit (t b : ℝ) :=
  2*((1+2*(1+2*1))*(2*b*exp (t*b)*t))^2

omit [DecidableEq L] in
theorem root_unit (t b : ℝ) (f : C(Msg L,ℝ)) (hf : ‖f‖ ≤ 1) :
    W.rootCharge t b f 1 ≤ rootUnit (Fintype.card L) t b := by
  have h := (W.test_norm f).trans hf
  unfold rootCharge testCharge rootUnit
  gcongr

omit [DecidableEq L] in
theorem move_unit (t b : ℝ) (f : C(Msg L,ℝ)) (hf : ‖f‖ ≤ 1) :
    W.changeFactor t b f 1 ≤ moveUnit t b := by
  have h := (W.test_norm f).trans hf
  unfold changeFactor testFactor valueSize moveUnit resSize testMove
  gcongr

omit [DecidableEq L] in
theorem value_unit (t b : ℝ) (f : C(Msg L,ℝ)) (hf : ‖f‖ ≤ 1) :
    W.valueSize t b f ≤ resSize t b 1 := by
  have h := (W.test_norm f).trans hf
  unfold valueSize resSize
  gcongr

omit [DecidableEq L] in
theorem deleted_unit (hp : 0 < ρ) (hD : 0 ≤ D) (f : C(Msg L,ℝ)) (hf : ‖f‖ ≤ 1) :
    W.deletedCap M t b d ρ n f 1 D ≤ residualUnit M t b d ρ * √(1/n+D) := by
  have ha := cap_bound M (t := t) (b := b) (n := n) hp hD
  have hc := cap_nonneg M (t := t) (b := b) (n := n) hp hD
  have hu := cap_nonneg M (t := t) (b := b) (n := 1) hp zero_le_one
  have hk : 0 ≤ coordScale t b d ρ := by unfold coordScale;positivity
  have hr : 0 ≤ rootUnit (Fintype.card L) t b := by unfold rootUnit;positivity
  have h₁ := cap_sqrt (by positivity : 0 ≤ 1/(n:ℝ)+D)
    (by positivity : 0 ≤ ((Fintype.card L:ℝ)^2 * coordScale t b d ρ) * cavityCap M t b ρ 1 1)
    ((mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (Fintype.card L:ℝ)^2*coordScale t b d ρ)).trans_eq
      (mul_assoc _ _ _).symm)
  have h₂ := cap_sqrt (by positivity : 0 ≤ 1/(n:ℝ)+D)
    (by positivity : 0 ≤ rootUnit (Fintype.card L) t b*cavityCap M t b ρ 1 1)
    ((mul_le_mul (W.root_unit t b f hf) ha hc hr).trans_eq (mul_assoc _ _ _).symm)
  have h₃ : 2/((n:ℝ)+1) ≤ 2*√(1/n+D) := by
    simpa only [← mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left (inverse_sqrt hD n).1 (by norm_num : (0:ℝ) ≤ 2)
  dsimp only [deletedCap,residualUnit]
  rw [add_mul,mul_assoc (moveUnit t b),add_mul,mul_assoc (resSize t b 1)]
  exact add_le_add (mul_le_mul (W.move_unit t b f hf) (add_le_add h₃ h₁) (by positivity)
    (by unfold moveUnit resSize testMove;positivity))
    (mul_le_mul (W.value_unit t b f hf) h₂ (by positivity) (by unfold resSize;positivity))

end Side
end Visibility
