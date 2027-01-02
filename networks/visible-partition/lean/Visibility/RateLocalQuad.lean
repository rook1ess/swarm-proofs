module
public import Visibility.RateLocal

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Quadratic functionals of the hidden part are local. -/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [DecidableEq L] [Fintype C] [DecidableEq C] {M : SBM L}
  {π : Grouping L C} {d b ρ K : ℝ}

/-- The Lipschitz constant of the coefficients after one insertion. -/
def stepCost (d b : ℝ) : ℝ := 8*b^2*(1/d)+4*b^2*(3*b/d^2)

theorem stepCost_eq (d b K : ℝ) :
    8*b^2*(K/d)+4*b^2*(3*b*K/d^2) = stepCost d b*K := by
  unfold stepCost
  ring

omit [DecidableEq L] in
theorem quadChild_lip (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {φ : L → L → C(Msg L,ℝ)} (h : ∀ a e, Soft K (φ a e)) (x v w : Msg L) :
    |form (hide M π v.val) (hide M π v.val) (coef₂ M π φ x v)-
      form (hide M π w.val) (hide M π w.val) (coef₂ M π φ x w)| ≤
      8*(stepCost d b*K)*(rough M π w+distance₁ v w)*distance₁ v w := by
  obtain ⟨c,-⟩ := SBM.some_pos x
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  have hD := dist_nonneg' v w
  have hr := rough_nonneg M π w
  have hr₂ := rough_le M π w
  have hc : 0 ≤ stepCost d b*K := by unfold stepCost;positivity
  have hτ (a e : L) : |coef₂ M π φ x v a e| ≤ stepCost d b*K := by
    apply (coef₂_abs (π := π) hd hw hK h x v a e).trans
    rw [← stepCost_eq]
    have : 0 ≤ 4*b^2*(K/d)+4*b^2*(3*b*K/d^2) := by positivity
    linarith
  have hη (a e : L) : |coef₂ M π φ x v a e-coef₂ M π φ x w a e| ≤
      stepCost d b*K*distance₁ v w := by
    have h₁ := coef₂_near (π := π) hd hw hK h x x v w a e
    rwa [dist_self',zero_add,stepCost_eq] at h₁
  have h₁ := form_near (β := rough M π w+2*distance₁ v w) (α := rough M π w)
    ((hide_rough (M := M) (π := π) v).le.trans (rough_shift M π v w))
    (hide_rough (M := M) (π := π) w).le
    ((hide_rough (M := M) (π := π) w).le.trans (by linarith)) (hide_lip (M := M) (π := π) v w)
    (hide_lip (M := M) (π := π) v w) hτ hη hc (by positivity)
  apply h₁.trans
  have h₂ : rough M π w*(rough M π w+2*distance₁ v w)*(stepCost d b*K*distance₁ v w) ≤
      2*(rough M π w+2*distance₁ v w)*(stepCost d b*K*distance₁ v w) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr₂ (by positivity)) (by positivity)
  have h₃ : 0 ≤ stepCost d b*K*(rough M π w*distance₁ v w) := by positivity
  linarith

/-- The mean over the vertices of a product of the hidden size and the move. -/
theorem rough_shift_mean {n : ℕ} [NeZero n] (Q : FiniteLaw (Labels n L))
    (P : FiniteLaw (Labels (n+1) L)) : (uniform (Fin n)).expect (fun i =>
      rough M π (SBM.vertex i Q)*distance₁ (SBM.vertex i.succ P) (SBM.vertex i Q)) ≤
      Real.sqrt (inner₂ M π (emp Q))*Real.sqrt (gapSize Q P) := by
  apply (expect_mul_le_l2 _ _ _).trans
  unfold l2
  have h₁ : (uniform (Fin n)).expect (fun i => rough M π (SBM.vertex i Q)^2) =
      inner₂ M π (emp Q) :=
    (emp_mean Q (f := fun u => rough M π u^2) ((rough_cont M π).pow 2)).symm
  rw [h₁]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- Quadratic functions of the hidden part, before and after one insertion. -/
theorem local_quad (hM : Margins M d b ρ) (hK : 0 ≤ K) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ φ : L → L → C(Msg L,ℝ), (∀ a e, Soft K (φ a e)) →
      Local M π J (fun _ => quad M π φ) ∧ Local M π J (quadMean M π φ) := by
  have hd := hM.low
  have hw := hM.kernel
  have hb : 0 < b := hd.trans_le hM.order
  let c := stepCost d b*K
  have hc : 0 ≤ c := by unfold c stepCost;positivity
  refine ⟨8*K+16*c,by positivity,?_⟩
  intro φ h
  constructor
  · apply Local.mono (K := 8*K) _ (by linarith)
    constructor
    · intro μ
      have hr := Real.sqrt_nonneg (inner₂ M π μ)
      constructor
      · intro u
        apply (quad_abs hK h u).trans
        nlinarith only [mul_nonneg hK (sq_nonneg (rough M π u)),
          mul_nonneg hK (sq_nonneg (Real.sqrt (inner₂ M π μ)))]
      · intro u v
        have hD := dist_nonneg' u v
        apply (quad_lip hK h u v).trans
        apply mul_le_mul_of_nonneg_right _ hD
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    · intro n _ Q P u
      rw [sub_self,abs_zero]
      exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (add_nonneg (rough_nonneg M π u)
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (gapSize_pos Q P).le)
  · apply Local.mono (K := 16*c) _ (by linarith)
    constructor
    · intro μ
      have hr := Real.sqrt_nonneg (inner₂ M π μ)
      have h₁ : Soft (c*Real.sqrt (inner₂ M π μ)^2) (quadMean M π φ μ) := by
        rw [Real.sq_sqrt (inner₂_nonneg M π μ)]
        have h₂ := quadMean_soft (π := π) hd hw hK h μ
        rwa [stepCost_eq] at h₂
      exact (soft_mild hc hr (root_inner μ) h₁).mono hr (by linarith)
    · intro n _ Q P u
      rw [quadMean_apply,quadMean_apply]
      have hsup (v : Msg L) :
          |form (hide M π v.val) (hide M π v.val) (coef₂ M π φ u v)| ≤ 4*c := by
        have h₁ := quadChild_lip (π := π) hd hw hK h u v (blur M π v)
        rw [rough_blur,zero_add] at h₁
        have h₂ : form (hide M π (blur M π v).val) (hide M π (blur M π v).val)
            (coef₂ M π φ u (blur M π v)) = 0 := Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun e _ => by
            rw [hide_msg,blur_blur,sub_self,zero_mul,zero_mul]
        have h₃ := two_sum ((hide_rough (M := M) (π := π) v).le.trans (rough_le M π v))
          ((hide_rough (M := M) (π := π) v).le.trans (rough_le M π v))
          (coef₂_abs (π := π) hd hw hK h u v) (by positivity)
        apply h₃.trans
        change _ ≤ 4*(stepCost d b*K)
        rw [← stepCost_eq]
        have : 0 ≤ 4*b^2*(K/d)+4*b^2*(3*b*K/d^2) := by positivity
        linarith
      have h₁ := emp_shift Q P (quadChild_cont (M := M) (π := π) φ u) hsup
        (fun i => quadChild_lip (π := π) hd hw hK h u (SBM.vertex i.succ P) (SBM.vertex i Q))
      apply h₁.trans
      have h₂ : (uniform (Fin n)).expect (fun i => 8*(stepCost d b*K)*
          (rough M π (SBM.vertex i Q)+distance₁ (SBM.vertex i.succ P) (SBM.vertex i Q))*
            distance₁ (SBM.vertex i.succ P) (SBM.vertex i Q)) =
          8*c*((uniform (Fin n)).expect (fun i => rough M π (SBM.vertex i Q)*
            distance₁ (SBM.vertex i.succ P) (SBM.vertex i Q))+shiftSq Q P) := by
        unfold shiftSq
        rw [← expect_add,← expect_mul_left]
        refine expect_congr _ fun i => ?_
        unfold c
        ring
      rw [h₂]
      have h₃ := rough_shift_mean (M := M) (π := π) Q P
      have h₄ : shiftSq Q P ≤ gapSize Q P := le_add_of_nonneg_right (by positivity)
      have h₅ := (gap_inverse Q P).1
      have h₆ : 2*(4*c)/((n:ℝ)+1) = 8*c*(1/((n:ℝ)+1)) := by ring
      have h₇ := mul_nonneg (rough_nonneg M π u) (Real.sqrt_nonneg (gapSize Q P))
      have h₈ := mul_nonneg (Real.sqrt_nonneg (inner₂ M π (emp Q)))
        (Real.sqrt_nonneg (gapSize Q P))
      rw [h₆]
      have h₉ : (uniform (Fin n)).expect (fun i => rough M π (SBM.vertex i Q)*
            distance₁ (SBM.vertex i.succ P) (SBM.vertex i Q))+shiftSq Q P+1/((n:ℝ)+1) ≤
          2*((rough M π u+Real.sqrt (inner₂ M π (emp Q)))*Real.sqrt (gapSize Q P)+
            gapSize Q P) := by linarith
      have h₁₀ := mul_le_mul_of_nonneg_left h₉ (by positivity : 0 ≤ 8*c)
      linarith

end Inside
end Visibility
