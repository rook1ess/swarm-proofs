module

public import Astra.Taylor

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L]

def tripleAvg (f : L → L → L → ℝ) :=
  (uniform L).expect fun a => (uniform L).expect fun b => (uniform L).expect fun c => f a b c

def pairSum (u : ℝ) (a b c : L) := (C a b+C a c+C b c)*u

def projects (w : L → L → L → ℝ) (u : ℝ) : Prop :=
  (∀ a b, (uniform L).expect (fun c => w a b c) = C a b*u) ∧
  (∀ a c, (uniform L).expect (fun b => w a b c) = C a c*u) ∧
  (∀ b c, (uniform L).expect (fun a => w a b c) = C b c*u)

theorem C_mean_rev (b : L) : (uniform L).expect (fun a => C a b) = 0 := by
  simp_rw [C_symm _ b]
  exact C_average b

theorem pair_projects (u : ℝ) : projects (pairSum (L := L) u) u := by
  refine ⟨fun a b => ?_,fun a c => ?_,fun b c => ?_⟩ <;>
    simp only [pairSum,expect_mul_right,expect_add,expect_const,C_average,C_mean_rev,add_zero,zero_add]

omit [DecidableEq L] in
theorem avg_add (w v : L → L → L → ℝ) :
    tripleAvg (fun a b c => w a b c + v a b c) = tripleAvg w + tripleAvg v := by
  simp only [tripleAvg,expect_add]

theorem projector {w : L → L → L → ℝ} {u : ℝ} (hw : projects w u) :
    tripleAvg (fun a b c => w a b c * pairSum u a b c) = 3*(qreal L-1)*u^2 := by
  let p := uniform L
  have h₀ (a : L) : p.expect (fun b => C a b*u*(C a b*u)) = (qreal L-1)*u^2 := by
    have he (b) : C a b*u*(C a b*u) = C a b ^ 2 * u ^ 2 := by ring
    simp only [he,p,expect_mul_right,C_second]
  have h₁ : tripleAvg (fun a b c => w a b c*(C a b*u)) = (qreal L-1)*u^2 := by
    simp only [tripleAvg,expect_mul_right,hw.1]
    change p.expect (fun a => p.expect (fun b => C a b*u*(C a b*u))) = _
    simp only [h₀,expect_const]
  have h₂ : tripleAvg (fun a b c => w a b c*(C a c*u)) = (qreal L-1)*u^2 := by
    unfold tripleAvg
    apply (p.expect_congr (g := fun _ => (qreal L-1)*u^2) _).trans (p.expect_const _)
    intro a
    rw [swap_expect p p (fun b c => w a b c*(C a c*u))]
    simp only [p,expect_mul_right,hw.2.1]
    exact h₀ a
  have h₃ : tripleAvg (fun a b c => w a b c*(C b c*u)) = (qreal L-1)*u^2 := by
    unfold tripleAvg
    rw [swap_expect p p (fun a b => p.expect fun c => w a b c*(C b c*u))]
    apply (p.expect_congr (g := fun _ => (qreal L-1)*u^2) _).trans (p.expect_const _)
    intro b
    rw [swap_expect p p (fun a c => w a b c*(C b c*u))]
    simp only [p,expect_mul_right,hw.2.2]
    exact h₀ b
  have he (a b c : L) : w a b c * pairSum u a b c =
      w a b c*(C a b*u)+w a b c*(C a c*u)+w a b c*(C b c*u) := by unfold pairSum; ring
  simp only [he,avg_add,h₁,h₂,h₃]
  ring

theorem quad_projection {w : L → L → L → ℝ} {u : ℝ} (hw : projects w u) :
    1+3*(qreal L-1)*u^2/2 ≤ tripleAvg (fun a b c => quad (w a b c)) := by
  let p := uniform L
  have h₀ : tripleAvg w = 0 := by
    simp only [tripleAvg,hw.1,expect_mul_right,C_average,zero_mul,expect_const]
  have h₁ := projector hw
  have h₂ := projector (pair_projects (L := L) u)
  have h : tripleAvg (fun a b c => 1 + w a b c + w a b c*pairSum u a b c -
      (pairSum u a b c*pairSum u a b c)/2) ≤ tripleAvg (fun a b c => quad (w a b c)) := by
    refine p.expect_mono fun a => p.expect_mono fun b => p.expect_mono fun c => ?_
    unfold quad
    nlinarith [sq_nonneg (w a b c - pairSum u a b c)]
  unfold tripleAvg at h₀ h₁ h₂ h ⊢
  simp only [expect_sub,expect_add,expect_div,expect_const] at h
  linarith

namespace Sym
variable (S : Sym L) {μ : Law L} {t : ℝ}

theorem three_projects (h : Invariant μ) (t : ℝ) :
    projects (S.three μ t) (S.lin t μ) := by
  have hx (a b) : (uniform L).expect (fun c => third μ a b c) = 0 := by
    rw [expect_uniform,third_total,zero_div]
  have hy (a c) : (uniform L).expect (fun b => third μ a b c) = 0 := by
    simp_rw [third_swap μ a _ c]; exact hx _ _
  have hz (b c) : (uniform L).expect (fun a => third μ a b c) = 0 := by
    simp_rw [third_rotate μ _ b c]; exact hx _ _
  refine ⟨fun a b => ?_,fun a c => ?_,fun b c => ?_⟩ <;>
    simp only [three,S.two_eq h,expect_add,expect_const,expect_mul_right,expect_mul_left,
      C_average,C_mean_rev,hx,hy,hz,zero_mul,mul_zero,zero_add,add_zero]

theorem mix3_lower (h : Invariant μ) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1)
    (hx : envelope L*sqSignal μ ≤ 1) :
    1+3*(qreal L-1)*S.lin t μ^2/2 - (envelope L*sqSignal μ)^3 ≤ S.mix3 μ t := by
  have hh := (uniform L).expect_mono fun a => (uniform L).expect_mono fun b =>
    (uniform L).expect_mono fun c => exp_lower (S.triple_bound h ht hr a b c) hx
  simp only [expect_sub,expect_const] at hh
  apply le_trans _ hh
  exact sub_le_sub (quad_projection (S.three_projects h t)) le_rfl

/-- The assortative quadratic coefficient and the signed third moment correction. -/
theorem expansion (h : Invariant μ) (hm : Centered μ) (ht : 0 ≤ t)
    (hr : t*S.r^2 ≤ 1) (hx : envelope L*sqSignal μ ≤ 1) :
    (qreal L-1)*(S.lin t μ + (qreal L-4)/2 * S.lin t μ^2 -
      2*S.lin t μ*S.cub t μ - (S.cub t μ)^2/2) - 6*(envelope L*sqSignal μ)^3 ≤
      (qreal L-1)*sqSignal (S.bpLaw ht hm) := by
  have he := S.avg2_lower h ht hr hx
  unfold quad at he
  linarith [S.second_lower ht hm,S.avg3_upper h ht hr hx,S.mix3_lower h ht hr hx,
    S.mix2_upper h ht hr hx]

end Sym
end Astra
