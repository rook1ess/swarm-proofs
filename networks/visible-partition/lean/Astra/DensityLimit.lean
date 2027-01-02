module

public import Astra.DensityConstant

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology

theorem sqrt_displacement {K x y : ℝ} (hk : 0 ≤ K) (hx : 0 < x) (hy : 0 ≤ y)
    (h : |x^2-y| ≤ K*x) : |x-Real.sqrt y| ≤ K := by
  have hs := Real.sqrt_nonneg y
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hx hs)
  rw [← abs_of_pos (add_pos_of_pos_of_nonneg hx hs),← abs_mul,
    show (x-Real.sqrt y)*(x+Real.sqrt y) = x^2-y by nlinarith [Real.sq_sqrt hy],
    abs_of_pos (add_pos_of_pos_of_nonneg hx hs)]
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) hk)

namespace Curve
open Astra.Sym

variable (L : Type) [Fintype L] [DecidableEq L] [Nontrivial L] {b : ℝ}

theorem cut_normalized (hq : 5 ≤ Fintype.card L) (hb : 0 < b) :
    (signal L b (cut L b)).normalized * (b+cut L b) = cut L b^2 := by
  let S := signal L b (cut L b)
  have hc := cut_pos L hq hb
  have he : S.r*(b+cut L b) = cut L b := by
    unfold S; rw [signal_eq L hb hc,div_mul_cancel₀ _ (by positivity)]
  have hv : S.r*S.threshold = cut L b := (cut_spec L hq hb).2
  change S.threshold*S.r^2*(b+cut L b) = _
  calc
    _ = S.r*S.threshold*(S.r*(b+cut L b)) := by ring
    _ = _ := by rw [he,hv,sq]

theorem cut_dense (hq : 5 ≤ Fintype.card L) (hb : 2 ≤ b) :
    |cut L b-Real.sqrt (denseConstant L*b)| ≤ 8*qreal L+1 := by
  have hp : 0 < b := by linarith
  let c := cut L b
  let S := signal L b c
  have hc : 0 < c := cut_pos L hq hp
  have hq' := qpos L
  have hv : S.normalized*(b+c) = c^2 := cut_normalized L hq hp
  have hs : S.r*(b+c) = c := by
    unfold S; rw [signal_eq L hp hc,div_mul_cancel₀ _ (by positivity)]
  have hh : S.r ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (add_pos hp hc)
    rw [hs]
    have hl : S.normalized < 1 := S.strict_KS hq
    have hu : c^2 < b+c := by linarith only [hv,mul_lt_mul_of_pos_right hl (add_pos hp hc)]
    by_contra! h
    have he : 2 < c := by linarith
    nlinarith
  have ha := S.dense_approx hq hh
  have ht := dense_constant_lt hq
  have ht' : 0 < denseConstant L := dense_constant_pos
  apply sqrt_displacement (by positivity) hc (by positivity)
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  have he := congrArg (fun x => 8*qreal L*x) hs
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl (add_pos hp hc).le,hv,he,mul_pos ht' hc,hc]
  · linarith only [mul_le_mul_of_nonneg_right hu (add_pos hp hc).le,hv,he,mul_lt_mul_of_pos_right ht hc]

/-- The large-b expansion with a coefficient characterized directly by sparse
    graph thresholds. No Gaussian formula is needed for this characterization. -/
theorem curve_dense (q : ℕ) [NeZero q] [Nontrivial (Fin q)] (hq : 5 ≤ q) :
    let τ := denseConstant (Fin q)
    τ ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ b : ℝ, 2 ≤ b →
      |aStar q b - (b+q*Real.sqrt (τ*b))| ≤ q*(8*(q:ℝ)+1) := by
  have hr : 5 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  refine ⟨⟨dense_constant_pos,dense_constant_lt hr⟩,fun b hb => ?_⟩
  rw [aStar_eq q hq (by linarith),boundary,add_sub_add_left_eq_sub]
  have hh := cut_dense (Fin q) hr hb
  simp only [qreal,Fintype.card_fin] at hh ⊢
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

end Curve
end Astra
