module
public import Visibility.ValidationMoments
public import Visibility.AdaptiveSpread

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Net Holdout ScoreTest
variable {L J : Type*} [Fintype L]
    (M : SBM L) {w m k j : ℕ} [NeZero k] [NeZero m] {s b d ε τ η : ℝ}

def badFit (j : ℕ) (s ε : ℝ) (J : Type*) [Fintype J]
    (z : Sample k L × Batch L k m) :=
  ¬ M.accurate j s ε (proposals J (j+1) z.1.2) z.1.1 (leaves z.2)

/-- Simultaneous control of the star moments over all grid candidates.
The index type J belongs to the test. The actual label type is L. -/
theorem fit_small (J : Type*) [Fintype J] [DecidableEq J] (j : ℕ)
    (hw : 0 < w) (hs : 0 < s) (hb : 1 ≤ b) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (w*m)] [NeZero m],
      ∀ M : SBM L, (∀ a i, M.kernel a i ≤ b) →
        prob (M.splitLaw s (w*m) m) (M.badFit j s ε J) ≤ η := by
  let u := min 1 (ε/4)
  have hu : 0 < u := lt_min zero_lt_one (by positivity)
  have hu' : u ≤ ε/4 := min_le_right _ _
  have h := tendsto_natCast_atTop_atTop.const_div_atTop (2*s^2*b^2)
  filter_upwards [(scaled_size hw).eventually (small_eventually hs hb),
    (scaled_size hw).eventually (h.eventually_lt_const (half_pos hε)),
    poly_budget J w ((2*(j:ℝ)+1)*2) (by positivity) (pow_pos hu 2) hη] with m hm he hc
  intro _ _ M hM
  rw [prob,splitLaw,expect_bind]
  apply le_trans _ ((M.joint (w*m) s).expect_const η).le
  apply expect_mono
  intro z
  have he' : 2*u + 2*s^2*b^2/↑(w*m:ℕ) ≤ ε := by linarith
  exact (M.validation_tail (m := m) hm.2 hM ⟨hu.le,min_le_left _ _⟩ he'
    (proposals J (j+1) z.2) z.1 j).trans hc

theorem accepts_packed (hs : 0 < s) (hb : ∀ a i, M.kernel a i ≤ b)
    (hd : 0 < d) {p : ℝ} (hp : ∀ a, p ≤ M.prior.weight a)
    (hr : τ + 4^j*ε ≤ p * ((Real.exp (-(Net.unit j*s*b))*(Net.unit j*s*d)/2)^2)^j)
    {U : J → Mark (Fin k)} {x : Labels k L} {v : Fans k m}
    (hf : M.accurate j s ε U x v) (ha : Pin.covered (M.Packed (j+1) d) U x) :
    passes j τ U v := by
  obtain ⟨i,hi⟩ := ha
  have he := apart_detects M.prior hp
    (mul_pos (Real.exp_pos _) (mul_pos (mul_pos (unit_pos j) hs) hd))
    (M.posn_apart hs hb hi)
  refine ⟨i,detects_transfer (m := M.profileAt j s x (U i)) ?_ hr he⟩
  intro l hl
  rw [abs_sub_comm]
  exact hf i l hl

theorem passed_packed (hs : 0 < s) (ht : 4^j*ε ≤ τ/2)
    {U : J → Mark (Fin k)} {x : Labels k L} {v : Fans k m}
    (hf : M.accurate j s ε U x v) (ha : passes j τ U v) :
    M.Packed (j+1) (τ/2/(Net.unit j*s)) (winner j τ U v) x := by
  obtain ⟨i,hi,h⟩ := winner_ok ha
  rw [hi]
  have he := detects_transfer (hf i) (show τ/2+4^j*ε ≤ τ by linarith) h
  exact M.posn_pack hs (detects_apart M.prior (M.posn_unit j hs _ _) he (j+1) le_rfl)

end SBM
end Visibility
