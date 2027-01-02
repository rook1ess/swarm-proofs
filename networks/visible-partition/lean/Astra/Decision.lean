module

public import Astra.Overlap

@[expose] public section
noncomputable section
namespace Astra

open FiniteLaw Equiv

variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]

/-- Bayes decision is a deterministic function of the observation alone. -/
def decision (p : FiniteLaw X) (K : X → FiniteLaw Y) (u : X → A → ℝ) (y : Y) : A :=
  (Finset.exists_max_image Finset.univ
    (fun a => (p.posterior K y).expect (fun x => u x a)) Finset.univ_nonempty).choose

def payoff (p : FiniteLaw X) (K : X → FiniteLaw Y) (u : X → A → ℝ) (f : Y → A) :=
  p.expect (fun x => (K x).expect (fun y => u x (f y)))

def optimum (p : FiniteLaw X) (K : X → FiniteLaw Y) (u : X → A → ℝ) :=
  payoff p K u (decision p K u)

theorem decision_max (p : FiniteLaw X) (K : X → FiniteLaw Y) (u : X → A → ℝ)
    (y : Y) (a : A) : (p.posterior K y).expect (fun x => u x a) ≤
      (p.posterior K y).expect (fun x => u x (decision p K u y)) :=
  (Finset.exists_max_image Finset.univ
    (fun b => (p.posterior K y).expect (fun x => u x b))
    Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ _)

omit [Fintype A] [Nonempty A] in
theorem payoff_eq (p : FiniteLaw X) (K : X → FiniteLaw Y) (u : X → A → ℝ)
    (f : Y → A) : payoff p K u f =
      (p.output K).expect (fun y => (p.posterior K y).expect (fun x => u x (f y))) :=
  (p.disintegrate K (fun x y => u x (f y))).symm

theorem payoff_le (p : FiniteLaw X) (K : X → FiniteLaw Y) (u : X → A → ℝ)
    (f : Y → A) : payoff p K u f ≤ optimum p K u := by
  rw [optimum, payoff_eq, payoff_eq]
  exact (p.output K).expect_mono fun y => decision_max p K u y (f y)

theorem random_payoff_le (p : FiniteLaw X) (K : X → FiniteLaw Y) (u : X → A → ℝ)
    (R : Y → FiniteLaw A) :
    (p.output K).expect (fun y => (R y).expect (fun a =>
      (p.posterior K y).expect (fun x => u x a))) ≤ optimum p K u := by
  rw [optimum, payoff_eq]
  apply expect_mono
  intro y
  exact ((R y).expect_mono (decision_max p K u y)).trans_eq ((R y).expect_const _)

theorem FiniteLaw.expect_four (p : FiniteLaw X) (f : X → ℝ) :
    p.expect f ^ 4 ≤ p.expect (fun x => f x ^ 4) := by
  simp only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (p.sq_expect_le_expect_sq f) 2).trans
    (p.sq_expect_le_expect_sq _)

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
  [Nontrivial L] (m : FiniteLaw V) (p : FiniteLaw (V → L)) (K : (V → L) → FiniteLaw Y)

def informationEnergy := (p.output K).expect (fun y => energy m (p.posterior K y))

def optimalGain := optimum p K (gain m)

theorem energy_le_optimal :
    informationEnergy m p K ≤ (qreal L - 1) * optimalGain m p K := by
  have h := (p.output K).expect_mono fun y => energy_le_replica_gain m (p.posterior K y)
  rw [expect_mul_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left (random_payoff_le p K (gain m) (p.posterior K))
    (qlarge L).le)

def lossFactor (L : Type*) [Fintype L] [DecidableEq L] :=
  (qreal (Perm L) / (qreal L - 1)) ^ 2 * qreal L ^ 2

theorem gain_bound (f : Y → V → L) :
    payoff p K (gain m) f ^ 4 ≤ lossFactor L * informationEnergy m p K := by
  rw [payoff_eq]
  apply ((p.output K).expect_four _).trans
  unfold informationEnergy
  rw [← expect_mul_left]
  apply expect_mono
  intro y
  apply (gain_four_le m (p.posterior K y) (f y)).trans_eq
  unfold lossFactor
  ring

theorem optimal_bound :
    optimalGain m p K ^ 4 ≤ lossFactor L * informationEnergy m p K :=
  gain_bound m p K _

/-- The event in the question, with an unscaled accuracy margin. -/
def win (δ : ℝ) (x y : V → L) : ℝ :=
  if 1 / qreal L + δ ≤ accuracy m x y then 1 else 0

def success (δ : ℝ) (f : Y → V → L) := payoff p K (win m δ) f
def optimalSuccess (δ : ℝ) := optimum p K (win m δ)

theorem success_le (δ : ℝ) (f : Y → V → L) :
    success m p K δ f ≤ optimalSuccess m p K δ :=
  payoff_le p K (win m δ) f

omit [DecidableEq V] in
theorem gain_ge_win (δ : ℝ) (x y : V → L) :
    qreal L * δ * win m δ x y ≤ gain m x y := by
  unfold win
  split
  · rename_i h
    rw [mul_one, gain_eq]
    have ht := mul_le_mul_of_nonneg_left h (qpos L).le
    rw [mul_add, mul_div_cancel₀ _ (qpos L).ne'] at ht
    linarith
  · rw [mul_zero]
    exact gain_nonneg m x y

omit [DecidableEq V] in
theorem gain_le_win {δ : ℝ} (hδ : 0 ≤ δ) (x y : V → L) :
    gain m x y ≤ qreal L * δ + qreal L * win m δ x y := by
  rw [gain_eq]
  unfold win
  split
  · have h := mul_le_mul_of_nonneg_left (accuracy_max m x y) (qpos L).le
    linarith [mul_nonneg (qpos L).le hδ]
  · rename_i h
    have ht := mul_le_mul_of_nonneg_left (not_le.mp h).le (qpos L).le
    rw [mul_add, mul_div_cancel₀ _ (qpos L).ne'] at ht
    linarith

theorem success_gain (δ : ℝ) (f : Y → V → L) :
    qreal L * δ * success m p K δ f ≤ payoff p K (gain m) f := by
  unfold success payoff
  simp only [← expect_mul_left]
  exact p.expect_mono fun x => (K x).expect_mono fun y => gain_ge_win m δ x (f y)

theorem success_bound (δ : ℝ) :
    qreal L * δ * optimalSuccess m p K δ ≤ optimalGain m p K :=
  (success_gain m p K δ (decision p K (win m δ))).trans (payoff_le p K _ _)

theorem gain_success {δ : ℝ} (hδ : 0 ≤ δ) :
    optimalGain m p K ≤ qreal L * δ + qreal L * optimalSuccess m p K δ := by
  let f := decision p K (gain m)
  have h := p.expect_mono fun x =>
    (K x).expect_mono fun y => gain_le_win m hδ x (f y)
  simp only [expect_add, expect_const, expect_mul_left] at h
  exact h.trans (by
    have hh := mul_le_mul_of_nonneg_left (success_le m p K δ f) (qpos L).le
    exact add_le_add le_rfl hh)

end Astra
