module

public import Astra.BernoulliVar

@[expose] public section
noncomputable section
namespace Astra.Binary
open Function FiniteLaw Signal

variable {X : Type*} [Fintype X] {t l h : ℝ}

theorem binary_odds_lip (s : Small t h) (hl : 0 < l) (hlh : l ≤ h)
    (w : X → ℝ) (hw : ∀ x, w x = l ∨ w x = h)
    (p r : FiniteLaw X) :
    (Real.log (r.expect fun x => oddsRatio t (w x)) -
      Real.log (p.expect fun x => oddsRatio t (w x)))^2 ≤
      (8/l)^2 * (r.expect w-p.expect w)^2 := by
  have hlo : 1/2 ≤ 1-t*l := by linarith [s.bound hlh]
  have hhi : 1/2 ≤ 1-t*h := by linarith [s.sparse]
  have h₀ := show 0 < 1-t*l by linarith
  have h₁ := show 0 < 1-t*h by linarith
  let a := (1-t)/((1-t*l)*(1-t*h))
  have ha : 0 < a := div_pos (sub_pos.mpr s.domain.2) (mul_pos h₀ h₁)
  have hu : a ≤ 4 := by
    rw [show a = (1-t)/((1-t*l)*(1-t*h)) from rfl,div_le_iff₀ (mul_pos h₀ h₁)]
    nlinarith [mul_le_mul hlo hhi (by norm_num) h₀.le,s.pos]
  have he (x : X) : oddsRatio t (w x) = oddsRatio t l + a*(w x-l) := by
    rcases hw x with hx|hx
    · simp [hx]
    · rw [hx]; unfold oddsRatio a; field_simp; ring
  have hh (q : FiniteLaw X) : l/2 ≤ q.expect (fun x => oddsRatio t (w x)) := by
    refine (q.expect_const _).symm.le.trans (q.expect_mono ?_)
    intro x
    have hw' : w x ∈ Set.Icc l h := by rcases hw x with hx|hx <;> rw [hx] <;>
      exact ⟨by linarith,by linarith⟩
    have hx := hl.trans_le hw'.1
    rw [oddsRatio,le_div_iff₀ (by linarith [s.bound hw'.2])]
    nlinarith [hw'.1,s.half,mul_nonneg hl.le (mul_pos s.pos hx).le,
      mul_le_mul_of_nonneg_right s.half hx.le]
  rw [← mul_pow]
  apply sq_le_sq.mpr
  refine (log_lower_lip (by positivity) (hh r) (hh p)).trans ?_
  simp only [he,expect_add,expect_const,expect_mul_left,expect_sub]
  rw [add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos ha,
    abs_mul,abs_of_pos (by positivity : 0 < 8/l)]
  calc
    _ ≤ 4* |r.expect w-p.expect w|/(l/2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) (by positivity)
    _ = _ := by field_simp; ring

end Astra.Binary

namespace Astra.Sym
open Binary FiniteLaw Signal

variable {L Z : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype Z]
  (S : Sym L) {n : ℕ} {t : ℝ} (s : Small (t/n) S.upper)
  (R : Signal (Labels n L) Z) (p : FiniteLaw (Labels n L))

theorem flip_delta (z : Z) (g : Graph n) (e : Edge n) (hg : g e = false) :
    let K := S.graphSignal s
    ((K.deltaLog R p z (toggle e g)) - (K.deltaLog R p z g))^2 ≤
      (8/S.lower)^2 * (((R.revise (K.revise p g) z).expect fun x => S.model.weights n x e) -
        ((K.revise p g).expect fun x => S.model.weights n x e))^2 := by
  intro K
  have he y : K.deltaLog R p z y = K.logMix (R.revise p z) y - K.logMix p y + R.logMix p z :=
    (sub_eq_iff_eq_add.mp (K.log_exchange R p y z))
  rw [he,he,add_sub_add_right_eq_sub,sub_sub_sub_comm,← revise_swap R K]
  unfold K graphSignal
  rw [flip_mean s _ _ _ _ hg,flip_mean s _ _ _ _ hg]
  have hlh : S.lower ≤ S.upper := by unfold lower; linarith [S.upper_ge,S.hr.1]
  apply binary_odds_lip s S.lower_pos hlh
  intro x
  change W S.r (x e.val.1) (x e.val.2) = _ ∨ W S.r (x e.val.1) (x e.val.2) = _
  simp only [W,C,upper,lower]
  split
  · exact Or.inr rfl
  · exact Or.inl (by ring)

end Astra.Sym
