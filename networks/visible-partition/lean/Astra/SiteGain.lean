module

public import Astra.SiteSwap

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory

variable {L : Type*} [Fintype L] [Nontrivial L] (S : Sym L)

def markBound := 4*S.upper^2

theorem markBound_pos : 0 < S.markBound := by
  have hh := zero_lt_one.trans_le S.upper_ge
  unfold markBound; positivity

def RegularTest (f : C(Msg L,ℝ)) :=
  ∀ D : Balanced L, ∀ x, S.evalStep D.val f x - f x ∈ Set.Icc 0 S.markBound

theorem eval_idle (f : C(Msg L,ℝ)) :
    S.evalStep (trivialLaw L) f = f := by
  ext x
  rw [S.eval_eq]
  change (∫ u, Λ (S.link x u) ∂Measure.dirac (origin L)) +
    (∫ u, S.advanceTest f x u ∂Measure.dirac (origin L)) = _
  rw [integral_dirac,integral_dirac,link_origin,Λ_one,advanceTest,link_origin,
    revise_trivial,one_mul,zero_add]

theorem probe_cap (μ : Law L) (x : Msg L) : S.probe μ x ≤ S.markBound := by
  refine (integral_mono (compact_int (S.log_link_cont x))
    (integrable_const S.markBound) ?_).trans_eq (by simp)
  intro y
  have he := S.link_upper x y
  change Λ (S.link x y) ≤ S.markBound
  refine (Λ_upper (S.link_pos _ _)).trans (le_trans (b := (2*S.upper)^2) (sq_le_sq.mpr ?_) ?_)
  · exact (show |S.link x y - 1| ≤ 2*S.upper by
      exact abs_le.mpr ⟨by linarith [S.link_pos x y,S.upper_ge],by linarith [S.upper_ge]⟩).trans
      (le_abs_self _)
  · apply le_of_eq; unfold markBound; ring

omit [Nontrivial L] in
theorem eval_zero (μ : Law L) (x : Msg L) :
    S.evalStep μ 0 x = S.probe μ x := by
  rw [eval_eq]
  simp [transfer,advanceTest]

theorem regular_zero : S.RegularTest 0 := by
  intro D x
  rw [eval_zero,ContinuousMap.zero_apply,sub_zero]
  exact ⟨S.probe_nonneg _ _,S.probe_cap _ _⟩

theorem eval_order (D : Balanced L) {f g : C(Msg L,ℝ)}
    (hg : ∀ x, g x - f x ∈ Set.Icc 0 S.markBound) (x : Msg L) :
    S.evalStep D.val g x - S.evalStep D.val f x ∈ Set.Icc 0 S.markBound := by
  rw [eval_eq,eval_eq,add_sub_add_left_eq_sub]
  change (∫ y, S.advanceTest g x y ∂D.val.toMeasure) -
    (∫ y, S.advanceTest f x y ∂D.val.toMeasure) ∈ _
  have h₁ := compact_int (μ := D.val.toMeasure) (S.advanceTest_right g x)
  have h₂ := compact_int (μ := D.val.toMeasure) (S.advanceTest_right f x)
  rw [← integral_sub h₁ h₂]
  constructor
  · apply integral_nonneg
    intro y
    simp only [advanceTest,Pi.zero_apply]
    rw [← mul_sub]; exact mul_nonneg (S.link_pos _ _).le (hg _).1
  have hi := (compact_int (μ := D.val.toMeasure) (S.link_cont_right x)).mul_const S.markBound
  have he (y : Msg L) : S.advanceTest g x y - S.advanceTest f x y ≤ S.link x y * S.markBound := by
    unfold advanceTest; rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hg _).2 (S.link_pos _ _).le
  refine (integral_mono (h₁.sub h₂) hi he).trans_eq ?_
  rw [integral_mul_const,link_mean _ D.property,one_mul]

theorem regular_next (D : Balanced L) {f : C(Msg L,ℝ)} (hf : S.RegularTest f) :
    S.RegularTest (S.evalStep D.val f) := by
  intro R x
  rw [S.eval_swap R.property D.property]
  exact S.eval_order D (hf R) x

def game (D : Balanced L) (f : C(Msg L,ℝ)) (k : ℕ) := S.payoff 1 D.val f k

theorem game_start (D : Balanced L) (f : C(Msg L,ℝ)) : S.game D f 0 = f (origin L) := by
  simp only [game,payoff,response_zero,site_zero,mul_zero,zero_add]

theorem game_step (D : Balanced L) (f : C(Msg L,ℝ)) (k : ℕ) :
    S.game D f (k+1) = S.game D (S.evalStep D.val f) k := S.payoff_succ 1 D.property f k

theorem game_gain (D R : Balanced L) {f : C(Msg L,ℝ)} (hf : S.RegularTest f) (k : ℕ) :
    S.game D (S.evalStep R.val f) k - S.game D f k ∈ Set.Icc 0 S.markBound := by
  induction k generalizing f with
  | zero => rw [game_start,game_start]; exact hf _ _
  | succ k ih =>
    rw [game_step,game_step,S.eval_swap D.property R.property]
    exact ih (S.regular_next D hf)

end Astra.Sym
