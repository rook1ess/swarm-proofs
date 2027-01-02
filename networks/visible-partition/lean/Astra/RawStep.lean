module

public import Astra.RootSlots

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {L : Type} [Fintype L] [Nontrivial L]

/-- A single change in a padded intensity, allowing non-centered inputs. -/
structure RawExtra (M a : ℝ) (A B D : Law L) : Prop where
  pos : 0 < M
  nonneg : 0 ≤ a
  change : ∀ f : Msg L → ℝ, Continuous f →
    M*((∫ u, f u ∂B.toMeasure) - ∫ u, f u ∂A.toMeasure) =
      a*((∫ u, f u ∂D.toMeasure) - f (origin L))

namespace Sym
variable (S : Sym L) {M a c : ℝ} {A B D : Law L} (h : RawExtra M a A B D)
    {f : C(Msg L,ℝ)} (hc : 0 ≤ c) (hf : ∀ x, |f x| ≤ c)

include hc hf in
theorem transfer_cap (μ : Law L) (x : Msg L) : |S.transfer μ f x| ≤ S.upper*c := by
  have hz : S.transfer μ 0 x = 0 := by simp [transfer,advanceTest]
  simpa only [hz,sub_zero] using S.transfer_dist μ f 0 x hc (by simpa using hf)

include hc hf in
theorem slot_cap (μ : Law L) (ha : a ∈ Set.Icc (0:ℝ) 1) (x : Msg L) :
    |S.slot a μ f x| ≤ Real.exp (a*(S.upper-1))*c := by
  rw [slot_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (sub_nonneg.mpr ha.2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (S.transfer_cap hc hf μ x) ha.1)
    (mul_le_mul_of_nonneg_left (hf x) (sub_nonneg.mpr ha.2))).trans
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (a*(S.upper-1))) hc)

include h in
theorem raw_rec (f : C(Msg L,ℝ)) (k : ℕ) :
    M*(S.response B f (k+1) - S.response A f (k+1)) =
    M*(S.response B (S.transfer A f) k - S.response A (S.transfer A f) k) +
      a*(S.response B (S.transfer D f) k - S.response B f k) := by
  have he : M • S.transfer B f + (-M) • S.transfer A f = a • S.transfer D f + (-a) • f := by
    ext x
    have hu := h.change _ (S.advanceTest_right f x)
    simp only [advanceTest,link_origin,one_mul,revise_trivial,mul_sub] at hu
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,neg_mul,← sub_eq_add_neg]
    exact hu
  have hx := congrArg (fun g => S.response B g k) he
  simp only [response_linear] at hx
  rw [response_succ,response_succ]
  linarith only [hx]

include hc hf h in
theorem raw_bound (k : ℕ) :
    |M*(S.response B f k - S.response A f k)| ≤ a*k*S.upper^k*(2*c) := by
  have hh := (one_pos.trans_le S.upper_ge).le
  induction k generalizing c f with
  | zero => simp [response_zero]
  | succ k ih =>
    rw [S.raw_rec h,Nat.cast_succ,pow_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul a,abs_of_nonneg h.nonneg]
    have he : ∀ x, |S.transfer D f x-f x| ≤ 2*(S.upper*c) := by
      intro x
      have h₁ := S.transfer_cap hc hf D x
      exact (abs_sub _ _).trans (by linarith [hf x,le_mul_of_one_le_left hc S.upper_ge])
    apply (add_le_add (ih (mul_nonneg hh hc) (S.transfer_cap hc hf A))
      (mul_le_mul_of_nonneg_left (S.response_dist B _ _ (by positivity) he k) h.nonneg)).trans_eq
    ring

end Sym
end Astra
