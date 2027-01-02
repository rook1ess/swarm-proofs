module
public import Visibility.PinCost
public import Visibility.LogAverage
public import Visibility.Contiguity

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real
namespace Pin
variable {X Y : Type*} [Fintype X] [Fintype Y] {p q : FiniteLaw X}

theorem variational_kl (hp : ∀ x, 0 < p.weight x) (hq : ∀ x, 0 < q.weight x) (f : X → ℝ) :
    p.expect f ≤ KL p q + q.expect (fun x => exp (f x)) - 1 := by
  have h (x) : p.weight x * f x ≤ p.weight x * log (p.weight x/q.weight x) +
      q.weight x * exp (f x) - p.weight x := by
    have he := mul_le_mul_of_nonneg_left
      (add_one_le_exp (f x - log (p.weight x/q.weight x))) (hp x).le
    rw [exp_sub,exp_log (div_pos (hp x) (hq x)),div_div_eq_mul_div,
      mul_div_cancel₀ _ (hp x).ne'] at he
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,p.total] at hh
  exact hh

theorem kl_output (hp : ∀ x, 0 < p.weight x) (hq : ∀ x, 0 < q.weight x)
    (K : X → FiniteLaw Y) (hu : ∀ y, 0 < (p.output K).weight y)
    (hv : ∀ y, 0 < (q.output K).weight y) :
    KL (p.output K) (q.output K) ≤ KL p q := by
  let f := fun y => log ((p.output K).weight y / (q.output K).weight y)
  have he : (q.output K).expect (fun y => exp (f y)) = 1 := by
    simp only [expect,f,exp_log (div_pos (hu _) (hv _)),mul_div_cancel₀ _ (hv _).ne']
    exact (p.output K).total
  rw [output_expect] at he
  have hh := (q.expect_mono (fun x => NoiseFloor.mean_exp (K x) f)).trans_eq he
  change (p.output K).expect f ≤ _
  rw [output_expect]
  exact (variational_kl hp hq (fun x => (K x).expect f)).trans (by linarith)

theorem event_kl (hp : ∀ x, 0 < p.weight x) (hq : ∀ x, 0 < q.weight x)
    (A : X → Prop) (u : ℝ) : u*prob p A ≤ KL p q + exp u * prob q A := by
  have he (x) : exp (u * hit A x) ≤ 1 + exp u * hit A x := by
    by_cases h : A x <;> simp [hit,h]
  have hh := q.expect_mono he
  rw [expect_add,expect_const,expect_mul_left] at hh
  rw [prob,prob,← expect_mul_left]
  exact (variational_kl hp hq _).trans (by linarith)

end Pin

/-- Eventual bounded relative entropy, with the data-generating law first. -/
def BoundedKL (P Q : GraphLaw) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
    (∀ g, 0 < (P n).weight g) ∧ (∀ g, 0 < (Q n).weight g) ∧ Pin.KL (P n) (Q n) ≤ B

namespace BoundedKL
variable {P Q : GraphLaw}

theorem absolute (h : BoundedKL P Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ A : Graph n → Prop,
      prob (Q n) A ≤ δ → prob (P n) A ≤ ε := by
  obtain ⟨B,hB,hh⟩ := h
  let u := (B+1)/ε
  have hu : 0 < u := by unfold u; positivity
  refine ⟨1/exp u,by positivity,?_⟩
  filter_upwards [hh] with n hn A hA
  have he := Pin.event_kl hn.1 hn.2.1 A u
  apply (mul_le_mul_iff_right₀ hu).mp
  apply he.trans
  apply (add_le_add hn.2.2 (mul_le_mul_of_nonneg_left hA (exp_pos _).le)).trans_eq
  rw [mul_div_cancel₀ _ (exp_pos _).ne']
  exact (div_mul_cancel₀ _ hε.ne').symm

theorem contiguous (h : BoundedKL P Q) : Contiguous Q P := by
  intro A ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := h.absolute (half_pos hε)
  filter_upwards [hh,ha.eventually_lt_const hδ] with n hn he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prob_nonneg _ _)]
  exact (hn _ he.le).trans_lt (half_lt_self hε)

end BoundedKL
end Visibility
