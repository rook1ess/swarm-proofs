module
public import Visibility.ValidationTail
public import Visibility.NetProposals

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
open Real
variable {L Y I : Type*} [Fintype Y] [Fintype I] [Fintype L]
    {ε u : ℝ}

theorem any_bound (P : FiniteLaw Y) (A : I → Y → Prop)
    (h : ∀ i, prob P (A i) ≤ ε) :
    prob P (fun y => ∃ i, A i y) ≤ Fintype.card I * ε := by
  have he (y) : hit (fun y => ∃ i, A i y) y ≤ ∑ i, hit (A i) y := by
    by_cases ha : ∃ i, A i y
    · obtain ⟨i,hi⟩ := ha
      apply le_trans _ (Finset.single_le_sum (f := fun i => hit (A i) y)
        (fun _ _ => (hit_mem _ _).1) (Finset.mem_univ i))
      apply (hit_mem _ _).2.trans
      simp [hit,hi]
    · simp only [hit,ite_eq_right ha]
      exact Finset.sum_nonneg fun _ _ => by split <;> simp
  apply (P.expect_mono he).trans
  rw [expect_sum]
  simpa only [prob,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => h i)

theorem power_tail (k : ℕ) (C : ℝ) (hu : 0 < u) :
    Tendsto (fun m : ℕ => C * (m:ℝ)^k * exp (-(u*m))) atTop (𝓝 0) := by
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hu)).const_mul (C/u^k)
  rw [mul_zero] at ht
  apply ht.congr
  intro m
  simp only [Function.comp_apply,mul_pow,mul_comm (m:ℝ) u]
  field_simp

theorem poly_budget (L : Type*) [Fintype L] [DecidableEq L] (w : ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hu : 0 < u) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (Fintype.card (Index L (w*m)):ℝ) * (C*exp (-(u*m))) ≤ ε := by
  let a := Fintype.card L+Fintype.card L*Fintype.card L
  let K := ((w:ℝ)^3+1)^a * w^3 * C
  filter_upwards [(power_tail (3*a+3) K hu).eventually_lt_const hε,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with m hm hm'
  have h : (Fintype.card (Index L (w*m)):ℝ) ≤
      (((w:ℝ)^3+1) * m^3)^a * ((w:ℝ)*m)^3 := by
    simp only [index_size,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow,add_mul,one_mul]
    exact add_le_add le_rfl (one_le_pow₀ (show 1 ≤ (m:ℝ) from hm'))
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C*exp (-(u*m)))).trans
  apply le_trans _ hm.le
  apply le_of_eq
  unfold K
  rw [mul_pow (_ + _),mul_pow (w:ℝ),pow_add,pow_mul]
  ring

end Net
end Visibility
