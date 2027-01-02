module

public import Astra.LowerMoment

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

def quad (x : ℝ) := 1+x+x^2/2

theorem exp_taylor {z b : ℝ} (hz : |z| ≤ b) (hb : b ≤ 1) :
    |Real.exp z - quad z| ≤ b^3 := by
  have he := Real.exp_bound (hz.trans hb) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  unfold quad
  apply he.trans
  have hp := pow_le_pow_left₀ (abs_nonneg z) hz 3
  linarith [pow_nonneg (abs_nonneg z) 3]

theorem exp_lower {z b : ℝ} (hz : |z| ≤ b) (hb : b ≤ 1) :
    quad z - b^3 ≤ Real.exp z := by linarith [(abs_le.mp (exp_taylor hz hb)).1]

theorem exp_upper {z b : ℝ} (hz : |z| ≤ b) (hb : b ≤ 1) :
    Real.exp z ≤ quad z + b^3 := by linarith [(abs_le.mp (exp_taylor hz hb)).2]

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

omit [Nontrivial L] in
theorem C_symm (a b : L) : C a b = C b a := by simp [C,eq_comm]

theorem C_abs (a b : L) : |C a b| ≤ qreal L :=
  abs_le.mpr ⟨by linarith [C_min a b,qlarge L],by linarith [C_max a b]⟩

theorem C_product (a b : L) :
    (uniform L).expect (fun c => C a c*C b c) = C a b := by
  rw [expect_uniform, sum_CC]
  exact mul_div_cancel_left₀ _ (qpos L).ne'

theorem C_quadratic (a : L) (u v : ℝ) :
    (uniform L).expect (fun b => quad (u + C a b * v)) =
      1+u+(u^2+(qreal L-1)*v^2)/2 := by
  have he (b) : quad (u + C a b * v) =
      1+u + C a b * (v+u*v) + (u^2 + C a b ^ 2 * v^2)/2 := by unfold quad; ring
  simp only [he,expect_add,expect_div,expect_mul_right,C_average,C_second,expect_const]
  ring

namespace Sym
variable (S : Sym L) {t : ℝ}

def lin (t : ℝ) (μ : Law L) := t*S.r^2*sqSignal μ
def cub (t : ℝ) (μ : Law L) := t*S.r^3*skew μ

theorem two_eq (h : Invariant μ) (t : ℝ) (a b : L) :
    S.two μ t a b = C a b * S.lin t μ := by
  rw [two,second_sym h, lin]; ring

theorem double_eq (h : Invariant μ) (t : ℝ) (a b : L) :
    S.three μ t a a b = (qreal L-1)*S.lin t μ + C a b*(2*S.lin t μ+S.cub t μ) := by
  simp only [three,S.two_eq h,third_sym h,C_same,cub]
  ring

omit [DecidableEq L] in
theorem lin_range (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1) :
    S.lin t μ ∈ Set.Icc (0 : ℝ) (sqSignal μ) :=
  ⟨mul_nonneg (mul_nonneg ht (sq_nonneg _)) (signal_nonneg _),
    mul_le_of_le_one_left (signal_nonneg _) hr⟩

def envelope (L : Type*) [Fintype L] := (3+qreal L)*qreal L

theorem two_bound (h : Invariant μ) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1) (a b : L) :
    |S.two μ t a b| ≤ qreal L * sqSignal μ := by
  rw [S.two_eq h,abs_mul, abs_of_nonneg (S.lin_range ht hr).1]
  exact mul_le_mul (C_abs _ _) (S.lin_range ht hr).2 (S.lin_range ht hr).1 (qpos L).le

theorem triple_bound (h : Invariant μ) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1) (a b c : L) :
    |S.three μ t a b c| ≤ envelope L * sqSignal μ := by
  have hr' : t*S.r^3 ≤ 1 := by
    rw [pow_succ,← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg ht (sq_nonneg _)) S.hr.2.le).trans hr
  have he : |t*S.r^3*third μ a b c| ≤ qreal L*((qreal L-1)*sqSignal μ) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg ht (pow_pos S.hr.1 _).le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans (third_bound h a b c)
  unfold three envelope
  have h₁ := abs_add_le (S.two μ t a b) (S.two μ t a c)
  have h₂ := abs_add_le (S.two μ t a b + S.two μ t a c) (S.two μ t b c)
  have h₃ := abs_add_le (S.two μ t a b + S.two μ t a c + S.two μ t b c)
    (t*S.r^3*third μ a b c)
  linarith [S.two_bound h ht hr a b, S.two_bound h ht hr a c,S.two_bound h ht hr b c,
    mul_nonneg (qpos L).le (signal_nonneg μ)]

theorem two_small (h : Invariant μ) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1) (a b : L) :
    |S.two μ t a b| ≤ envelope L * sqSignal μ := by
  apply (S.two_bound h ht hr a b).trans
  exact mul_le_mul_of_nonneg_right (by unfold envelope; nlinarith [qpos L]) (signal_nonneg _)

theorem avg2_lower (h : Invariant μ) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1)
    (hx : envelope L * sqSignal μ ≤ 1) :
    quad ((qreal L-1)*S.lin t μ) - (envelope L*sqSignal μ)^3 ≤ S.avg2 μ t := by
  apply ((uniform L).expect_const _).symm.trans_le
  apply expect_mono
  intro a
  have he := exp_lower (S.two_small h ht hr a a) hx
  rw [S.two_eq h, C_same] at he ⊢
  exact he

theorem mix2_upper (h : Invariant μ) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1)
    (hx : envelope L * sqSignal μ ≤ 1) :
    S.mix2 μ t ≤ 1 + (qreal L-1)*S.lin t μ ^2 / 2 + (envelope L*sqSignal μ)^3 := by
  apply le_trans _ ((uniform L).expect_const _).le
  apply expect_mono
  intro a
  apply ((uniform L).expect_mono fun b => exp_upper (S.two_small h ht hr a b) hx).trans_eq
  simp only [S.two_eq h,expect_add,expect_const]
  simpa using C_quadratic a 0 (S.lin t μ)

theorem avg3_upper (h : Invariant μ) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1)
    (hx : envelope L * sqSignal μ ≤ 1) :
    S.avg3 μ t ≤ 1+(qreal L-1)*S.lin t μ+
      (((qreal L-1)*S.lin t μ)^2+(qreal L-1)*(2*S.lin t μ+S.cub t μ)^2)/2 +
      (envelope L*sqSignal μ)^3 := by
  apply le_trans _ ((uniform L).expect_const _).le
  apply expect_mono
  intro a
  apply ((uniform L).expect_mono fun b => exp_upper (S.triple_bound h ht hr a a b) hx).trans_eq
  simp only [S.double_eq h,expect_add,expect_const,C_quadratic]

end Sym
end Astra
