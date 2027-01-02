module
public import Visibility.SampleSeries

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real Function Astra.Binary

namespace Star
variable {n k : ℕ}

def neighbors (z : Fin k → Fin n) := bits n (occupied z)

open scoped Classical in
def factor (t : ℝ) (z : Fin k → Fin n) :=
  if Injective z then exp t / (t/n)^k else 0

theorem factor_nonneg {t : ℝ} (ht : 0 ≤ t) (z : Fin k → Fin n) :
    0 ≤ factor t z := by unfold factor; split <;> positivity

end Star

namespace SBM
open Visibility.Star
variable {L : Type*} [Fintype L] {n k : ℕ} (M : SBM L) {t b : ℝ}

/-- Conditional law of the incident Bernoulli edges, given the old posterior
and the new type. -/
def fanGiven (t : ℝ) (Q : FiniteLaw (Labels n L)) (a : L) := Q.output (M.fan t a)

def birth (t : ℝ) (Q : FiniteLaw (Labels n L)) := M.prior.output (M.fanGiven t Q)

def newRoot (t : ℝ) (Q : FiniteLaw (Labels n L)) (y : Obs (Fin n)) : Msg L :=
  let p := M.prior.posterior (M.fanGiven t Q) y
  ⟨p.weight,p.nonneg,p.total⟩

def listMass (t : ℝ) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :=
  ∑ a, M.listed t a Q z

variable (sm : Small (t/n) b) (hu : ∀ a c, M.kernel a c ≤ b)
include sm hu

theorem birth_pos (Q : FiniteLaw (Labels n L)) (y : Obs (Fin n)) :
    0 < (M.birth t Q).weight y :=
  expect_pos _ fun a => expect_pos _ fun x => trial_pos (M.fan_valid sm hu a x) _

theorem list_factor (a : L) (x : Labels n L) (z : Fin k → Fin n) :
    M.listWeight t a x z =
      factor t z * (M.prior.weight a * (M.fan t a x).weight (neighbors z)) := by
  classical
  by_cases hi : Injective z
  · have he : (occupied z).card = k := by
      rw [occupied,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
    rw [listWeight,factor,neighbors,fan,trial_bits _ _ (M.fan_valid sm hu a x),he]
    simp only [hi,↓reduceIte,vacuum,occupied,Finset.prod_image hi.injOn]
    have hn := sm.pos.ne'
    field_simp
  · simp [listWeight,factor,hi]

theorem listed_factor (a : L) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :
    M.listed t a Q z =
      factor t z * (M.prior.weight a * (M.fanGiven t Q a).weight (neighbors z)) := by
  simp only [listed,M.list_factor sm hu,expect_mul_left]
  rfl

theorem mass_factor (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :
    M.listMass t Q z = factor t z * (M.birth t Q).weight (neighbors z) := by
  simp only [listMass,M.listed_factor sm hu,← Finset.mul_sum]
  rfl

theorem mass_type (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) (a : L) :
    M.listMass t Q z * (M.newRoot t Q (neighbors z)).val a = M.listed t a Q z := by
  rw [M.mass_factor sm hu,M.listed_factor sm hu,mul_assoc]
  exact congrArg (factor t z * ·) (M.prior.bayes (M.fanGiven t Q) a _)

theorem listed_nonneg (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :
    0 ≤ M.listMass t Q z := by
  have ht : 0 < t := by
    by_cases h : n = 0
    · exfalso; simpa [h] using sm.pos
    simpa using (lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero h))).mp sm.pos
  rw [M.mass_factor sm hu]
  exact mul_nonneg (factor_nonneg ht.le _) ((M.birth t Q).nonneg _)

end SBM
end Visibility
