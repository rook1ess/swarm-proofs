module

public import Astra.Constructed

@[expose] public section
noncomputable section
namespace Astra
open Astra.Comp Binary Supply Signal

theorem rectangle (M : ℝ) (f : ℝ → ℝ → ℝ) (h : Continuous (Function.uncurry f)) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Set.Icc (0:ℝ) M, ∀ b ∈ Set.Icc (0:ℝ) M, |f t b| ≤ B := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := M)).prod (isCompact_Icc (a := (0:ℝ)) (b := M))).bddAbove_image
    (f := fun x : ℝ × ℝ => |f x.1 x.2|) h.abs.continuousOn
  exact ⟨|B|+1,by positivity,fun t ht b hb =>
    (hB ⟨(t,b),⟨ht,hb⟩,rfl⟩).trans (by linarith [le_abs_self B])⟩

namespace Sym
variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)

def chargeA (M t b : ℝ) := 3*(2*S.cavityLip t + 9*S.hitCost t + S.slotCharge M t b^2)
def chargeB (t b : ℝ) := 3*((S.starFactor t+S.cavityLip t)*Real.sqrt (S.cavityCost t b))

omit [Nontrivial L] in
theorem charge_bounds (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc (0:ℝ) M, ∀ b ∈ Set.Icc (0:ℝ) M,
      S.chargeA M t b ≤ C ∧ S.chargeB t b ≤ C := by
  obtain ⟨B,hB,h⟩ := rectangle M (S.chargeA M) (by
    unfold Function.uncurry chargeA cavityLip proxyLip hitCost slotCharge; fun_prop)
  obtain ⟨D,hD,g⟩ := rectangle M S.chargeB (by
    unfold Function.uncurry chargeB starFactor cavityLip proxyLip momentCost maxCoef cavityCost
    fun_prop (disch := exact S.lower_pos.ne'))
  refine ⟨B+D, by positivity,fun t ht b hb => ⟨?_,?_⟩⟩
  · exact (le_abs_self _).trans ((h t ht b hb).trans (le_add_of_nonneg_right hD.le))
  · exact (le_abs_self _).trans ((g t ht b hb).trans (le_add_of_nonneg_left hB.le))

variable [DecidableEq L] {n : ℕ} [NeZero n] {t : ℝ}

theorem finiteCharge_eq {Y : Type} [Fintype Y] (B : Signal (Labels n L) Y)
    (s : Small (t/n) S.upper) (M b : ℝ) :
    S.finiteCharge B s M b =
      S.chargeA M t b*unitRate n +
        S.chargeB t b*Real.sqrt (S.gainNoise (S.data B s) 1) := by
  have hh : 0 ≤ S.cavityCost t b := by unfold cavityCost; positivity
  unfold finiteCharge cavityCharge chargeA chargeB unitRate
  rw [Real.sqrt_mul hh]; ring

theorem residual_cap {M : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] (x : State S n), Constructed x → 2 ≤ n →
      ∀ {t : ℝ} (s : Small (t/n) S.upper) (j : ℕ) (H : Fits M t (x.supply.noise n j)),
        S.errorMoment (S.data (S.padded x.signal j) s) M (Supply.raw H) ≤
          C*(unitRate n+Real.sqrt (S.noiseSlope x.signal s (j+1)-S.noiseSlope x.signal s j)) := by
  obtain ⟨B,hB,h⟩ := S.charge_bounds M
  let A := sampleConstant (Fintype.card L) 2 S.residualRate
  have hp : 0 ≤ A := sampleConstant_nonneg _ _ _
  refine ⟨A*B+1,by positivity,?_⟩
  intro n _ x hx hn t s j H
  have hb := (x.supply.noise n j).nonneg
  have ht := H.time
  obtain ⟨h₁,h₂⟩ := h t ⟨ht,by linarith [H.cap]⟩ _
    ⟨hb,show (x.supply.noise n j).mass ≤ M by linarith [H.cap]⟩
  apply (hx.residual hn s j H).trans
  rw [finiteCharge_eq,noise_gain]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (add_nonneg (unitRate_pos n).le (Real.sqrt_nonneg _)))
  rw [mul_assoc, mul_add B]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h₁ (unitRate_pos n).le)
    (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _))) hp

end Sym
end Astra
