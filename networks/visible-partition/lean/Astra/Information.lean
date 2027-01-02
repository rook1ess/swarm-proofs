module

public import Astra.NoisyPin

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary

theorem strong_Λ {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : x ≤ h) (hv : y ≤ h) :
    (x-y)^2 ≤ 6*h*(Λ x - Λ y - Real.log y * (x-y)) := by
  have hp := div_pos hx hy
  have hb : x/y ≤ 2*(h/y) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hy.le
  have he := mul_le_mul_of_nonneg_left (Λ_lower hp hb) (sq_nonneg y)
  have hm : (x-y)^2 ≤ (4*h+2*y) * (y*Λ (x/y)) := by
    convert he using 1
    · field_simp
    · field_simp
  have hle := mul_le_mul_of_nonneg_right (show 4*h+2*y ≤ 6*h by linarith)
    (mul_nonneg hy.le (Λ_nonneg hp))
  have hq := Λ_remainder hx hy
  unfold remainder at hq
  rw [hq]
  exact hm.trans hle

namespace Signal
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  (A : Signal X Y) (p : FiniteLaw X) (B : X → FiniteLaw Z) {h : ℝ}

def secondCost := A.base.expect (fun y => A.mix p y ^ 2)

theorem second_gain (hh : ∀ x y, A.lr x y ≤ h) :
    p.after B A.secondCost - A.secondCost p ≤ 6*h*(p.after B A.cost - A.cost p) := by
  have hb (r : FiniteLaw X) (y : Y) : A.mix r y ≤ h :=
    (r.expect_mono (fun x => hh x y)).trans_eq (r.expect_const _)
  unfold after secondCost
  simp only [cost_eq]
  rw [swap_expect (p.output B) A.base,swap_expect (p.output B) A.base,
      ← expect_sub,← expect_sub,← expect_mul_left]
  apply expect_mono
  intro y
  let f := fun z => A.mix (p.posterior B z) y
  let a := A.mix p y
  have he : (p.output B).expect f = a := p.replica_marginal B _
  have hle (z) : (f z-a)^2 ≤ 6*h*(Λ (f z) - Λ a - Real.log a * (f z - a)) :=
    strong_Λ (A.mix_pos _ _) (A.mix_pos _ _) (hb _ _) (hb _ _)
  have hi := (p.output B).expect_mono hle
  have heq := (p.output B).expect_sq_sub_expect f
  rw [he] at heq
  rw [heq,expect_mul_left,expect_sub,expect_sub,expect_mul_left,expect_sub,he,expect_const,
    expect_const,sub_self,mul_zero,sub_zero] at hi
  exact hi

end Signal

namespace Sym
open Direction
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
    {n : ℕ} [NeZero n] (p : FiniteLaw (Labels n L))

theorem monitor_eq : S.model.monitor p = qreal L * (noisy S n).secondCost p := by
  change _ = qreal L * ((uniform (Fin n)).bind (fun _ => uniform L)).expect _
  rw [Model.monitor,expect_bind,← expect_mul_left]
  apply expect_congr
  intro i
  rw [expect_uniform]
  change _ = qreal L * (_/qreal L)
  rw [mul_div_cancel₀ _ (qpos L).ne']
  unfold Model.tests
  apply Finset.sum_congr rfl
  intro a _
  simp only [Signal.mix,noisy_lr]; rfl

theorem noisy_bound (x : Labels n L) (z : Fin n × L) : (noisy S n).lr x z ≤ S.upper :=
  S.row_upper _ _

def corrCost := S.width^2 / (4*S.r^2) * (qreal L * (6*S.upper))

omit [DecidableEq L] in
theorem corrCost_pos : 0 < S.corrCost := by
  have h := S.width_pos
  have h' := S.hr.1
  have hq := qpos L
  have hu := zero_lt_one.trans_le S.upper_ge
  unfold corrCost; positivity

theorem energy_gain :
    (S.model.jointEnergy p - S.model.productEnergy p)^2 ≤
    S.corrCost * (p.after (noisy S n).send (noisy S n).cost - (noisy S n).cost p) := by
  let R := noisy S n
  have he := S.read_control p
  have heq : S.model.monitor (n := n) = fun r => qreal L * R.secondCost r := funext (S.monitor_eq)
  rw [heq,after,expect_mul_left,← mul_sub] at he
  have hh := R.second_gain p R.send (S.noisy_bound (n := n))
  have hk := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (qpos L).le)
    (show 0 ≤ S.width^2/4 by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos S.hr.1 2)
  refine (he.trans hk).trans_eq ?_
  unfold corrCost R
  have hr := S.hr.1
  field_simp

end Sym
end Astra
