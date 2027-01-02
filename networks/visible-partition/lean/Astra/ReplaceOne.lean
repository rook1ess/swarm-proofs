module

public import Astra.SiteGain

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Supply

variable {L : Type*} [Fintype L] [Nontrivial L]

structure Extra (M a : ℝ) (A B D : Balanced L) : Prop where
  pos : 0 < M
  nonneg : 0 ≤ a
  change : ∀ f : Msg L → ℝ, Continuous f →
    M*((∫ u, f u ∂B.val.toMeasure) - ∫ u, f u ∂A.val.toMeasure) =
      a*((∫ u, f u ∂D.val.toMeasure) - f (origin L))

namespace Sym
variable (S : Sym L) {M a : ℝ} {A B D : Balanced L} (h : Extra M a A B D)

omit [Nontrivial L] in
theorem eval_integral (μ : Law L) (f : C(Msg L,ℝ)) (x : Msg L) :
    S.evalStep μ f x =
      ∫ y, Λ (S.link x y) + S.advanceTest f x y ∂μ.toMeasure := by
  rw [integral_add (compact_int (S.log_link_cont x)) (compact_int (S.advanceTest_right f x))]
  exact S.eval_eq _ _ _

include h in
theorem extra_eval (f : C(Msg L,ℝ)) :
    M • (S.evalStep B.val f - S.evalStep A.val f) =
    a • (S.evalStep D.val f - f) := by
  ext x
  simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,eval_integral]
  have he := h.change _ ((S.log_link_cont x).add (S.advanceTest_right f x))
  simpa only [Pi.add_apply,advanceTest,link_origin,Λ_one,one_mul,
    revise_trivial,zero_add] using he

theorem game_lin (p : Balanced L) {f g f' g' : C(Msg L,ℝ)} (k : ℕ)
    (he : M • (f-g) = a • (f'-g')) :
    M*(S.game p f k - S.game p g k) = a*(S.game p f' k - S.game p g' k) := by
  have hh (x y : C(Msg L,ℝ)) : S.game p x k - S.game p y k = S.response p.val (x-y) k := by
    have h₁ := S.response_linear p.val x y 1 (-1) k
    simp only [one_smul,neg_one_smul,one_mul,neg_one_mul,← sub_eq_add_neg] at h₁
    rw [game,game,payoff,payoff,add_sub_add_left_eq_sub,h₁]
  rw [hh,hh,← response_scale,← response_scale,he]

include h in
theorem game_rec (f : C(Msg L,ℝ)) (k : ℕ) :
    M*(S.game B f (k+1) - S.game A f (k+1)) =
    M*(S.game B (S.evalStep A.val f) k - S.game A (S.evalStep A.val f) k) +
      a*(S.game B (S.evalStep D.val f) k - S.game B f k) := by
  rw [game_step,game_step,← S.game_lin B k (S.extra_eval h f)]
  ring

include h in
theorem game_linear_bound (k : ℕ) {f : C(Msg L,ℝ)} (hf : S.RegularTest f) :
    M*(S.game B f k - S.game A f k) ∈ Set.Icc 0 (a*k*S.markBound) := by
  induction k generalizing f with
  | zero => simp [game_start]
  | succ k ih =>
    rw [S.game_rec h,Nat.cast_succ]
    have hb := ih (S.regular_next A hf)
    have hg := S.game_gain B D hf k
    exact ⟨add_nonneg hb.1 (mul_nonneg h.nonneg hg.1),
      (add_le_add hb.2 (mul_le_mul_of_nonneg_left hg.2 h.nonneg)).trans_eq (by ring)⟩

include h in
theorem game_linear_error (k : ℕ) {f : C(Msg L,ℝ)} (hf : S.RegularTest f) :
    |M^2*(S.game B f k - S.game A f k) -
      a*M*k*(S.game A (S.evalStep D.val f) (k-1) - S.game A f (k-1))| ≤
    a^2*k*(k-1 : ℝ)*S.markBound := by
  induction k generalizing f with
  | zero => simp [game_start]
  | succ k ih =>
    let d := S.evalStep D.val f
    let b := S.evalStep A.val f
    have h₁ : |M^2*(S.game B b k - S.game A b k) -
        a*M*k*(S.game A d k - S.game A f k)| ≤ a^2*k*(k-1 : ℝ)*S.markBound := by
      cases k with
      | zero => simp [game_start]
      | succ k =>
        have he := ih (S.regular_next A hf)
        rw [Nat.succ_sub_one,← S.eval_swap A.property D.property] at he
        unfold b d
        rw [S.game_step A (S.evalStep D.val f),S.game_step A f]
        exact he
    have h₂ := S.game_linear_bound h k hf
    have h₃ := S.game_linear_bound h k (S.regular_next D hf)
    have h₄ : |a * (M*(S.game B d k-S.game A d k) - M*(S.game B f k-S.game A f k))| ≤
        a*(a*k*S.markBound) := by
      rw [abs_mul,abs_of_nonneg h.nonneg]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by dsimp [d]; linarith [h₂.2,h₃.1],
        by dsimp [d]; linarith [h₂.1,h₃.2]⟩) h.nonneg
    rw [Nat.succ_sub_one,Nat.cast_succ]
    have hr := congrArg (fun z => M*z) (S.game_rec h f k)
    dsimp only [d,b] at *
    have hz := mul_nonneg h.nonneg (le_trans h₂.1 h₂.2)
    rcases abs_le.mp h₁ with ⟨h₅,h₆⟩
    rcases abs_le.mp h₄ with ⟨h₇,h₈⟩
    apply abs_le.mpr
    constructor <;> linarith only [hr,h₅,h₆,h₇,h₈,hz]

end Sym
end Astra
