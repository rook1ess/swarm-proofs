module
public import Visibility.SparseBudget
public import Visibility.EntropyUpper

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Visibility.Star Real Astra.Binary Grow
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {T ε : ℝ}

theorem sparse_cavityError (t b : ℝ) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, cavityError t b q z.1 z.2 ≤ ε := by
  have hm := (step_zero (q:ℝ)).sqrt
  have hn := (tendsto_natCast_atTop_atTop.const_div_atTop (2*t^2*b^2+t*b+1)).add
    (step_zero (2*t*b))
  simp only [sqrt_zero,zero_add,rootStep] at hm hn
  filter_upwards [budget_large.eventually (hm.eventually_lt_const (half_pos hε)),
    size_large.eventually (hn.eventually_lt_const (half_pos hε))] with z h₁ h₂
  exact (add_le_add h₂.le h₁.le).trans_eq (add_halves _)

theorem sparse_root_limit (hT : 0 < T) (f : C(Msg L,ℝ)) (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, let m := z.1; let n := z.2; ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      ∀ {Y : Type} [Fintype Y] (K : Labels n L → FiniteLaw Y),
        sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m
          (fun Q => |M.rootTest t f Q - M.bpValue t (emp Q) f|) ≤ ε := by
  obtain ⟨b₀,hb₀,hu₀⟩ := M.bound
  let b := max 1 b₀
  have hb : 1 ≤ b := le_max_left _ _
  have hb' := zero_lt_one.trans_le hb
  have hu (a d) : M.kernel a d ≤ b := (hu₀ _ _).trans (le_max_right _ _)
  let δ := ε / 2 / exp (T*b)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,hl⟩ := uniform_penalty f hδ
  let A := (‖f‖+2*C) * exp (T*4*b)
  have ha : 0 < A := by unfold A; positivity
  filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),size_large.eventually
    (small_eventually hT hb),sparse_cavityError T b (Fintype.card L)
    (show 0 < ε / 2 / A by positivity)] with z hm hn hsmall
  rcases z with ⟨m,n⟩
  dsimp only at *
  intro _ t ht Y _ K
  have sm := hn.2.reduce (div_pos ht.1 hn.1)
    (div_le_div_of_nonneg_right ht.2 hn.1.le)
  apply (M.birth_bp sm hu hm K f hC.le hδ.le hl).trans
  rw [← mul_assoc]
  apply le_trans _ (add_halves ε).le
  apply add_le_add
  · have ht' := ht.1
    have he' := ht.2
    have ha' : (‖f‖+2*C) * exp (t*4*b) ≤ A := by unfold A; gcongr
    apply (mul_le_mul ha' (cavity_mono ht.1.le ht.2 hb'.le _ _ _)
      (cavityError_nonneg ht.1.le hb'.le _ _ _) ha.le).trans
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp hsmall
  · rw [mul_comm]
    apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ht.2 hb'.le)) hδ.le).trans_eq
    exact div_mul_cancel₀ _ (exp_pos _).ne'

theorem sparse_birth_kl_limit (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, let m := z.1; let n := z.2; ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      ∀ {Y : Type} [Fintype Y] (K : Labels n L → FiniteLaw Y),
        sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m
          (fun Q => |M.birthKL t Q - M.psi t (emp Q)|) ≤ ε := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  have hb' := zero_lt_one.trans_le hb
  let c := max 2 (max b d⁻¹)
  have h₂ : 2 ≤ c := le_max_left _ _
  have hc : b ≤ c := (le_max_left b d⁻¹).trans (le_max_right _ _)
  have hdc : d⁻¹ ≤ c := (le_max_right b d⁻¹).trans (le_max_right _ _)
  have hc' := hb'.trans_le hc
  let A := 2*exp (T*b)*exp (T*c*4*b)
  have ha : 0 < A := by unfold A; positivity
  have hz := (tendsto_natCast_atTop_atTop.const_div_atTop (2*T^2+T)).const_mul (exp (T*c*b))
  rw [mul_zero] at hz
  filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),size_large.eventually
    (small_eventually hT hb),sparse_cavityError T b (Fintype.card L)
    (show 0 < ε / 2 / A by positivity),
    size_large.eventually (hz.eventually_lt_const (half_pos hε))] with z hm hn hs hr
  rcases z with ⟨m,n⟩
  dsimp only at *
  intro _ t ht Y _ K
  have sm := hn.2.reduce (div_pos ht.1 hn.1)
    (div_le_div_of_nonneg_right ht.2 hn.1.le)
  apply (M.birth_entropy ht.1 hd sm hw hc hdc h₂ hm K).trans
  rw [← mul_assoc]
  apply le_trans _ (add_halves ε).le
  have ht' := ht.1
  have he' := ht.2
  apply add_le_add
  · have ha' : 2*exp (t*b)*exp (t*c*4*b) ≤ A := by unfold A; gcongr
    apply (mul_le_mul ha' (cavity_mono ht.1.le ht.2 hb'.le _ _ _)
      (cavityError_nonneg ht.1.le hb'.le _ _ _) ha.le).trans
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp hs
  · apply le_trans _ hr.le
    gcongr

theorem sparse_remove_limit (hT : 0 < T) (F : C(Msg L × Law L,ℝ)) (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, let m := z.1; let n := z.2; ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      let s := oldDensity n t
      |M.graphEval t m (localTest F (0 : Fin (n+1))) -
        M.graphEval (n := n) s m (M.singleTest s F)| ≤ ε := by
  obtain ⟨_,b,_,hb,hw⟩ := M.two_sided_bound
  have hp := zero_lt_one.trans_le hb
  have h₄ : 0 < ε/4 := by positivity
  obtain ⟨C,hC,h⟩ := M.remove_root F h₄
  have h₀ := (((step_zero (Fintype.card L:ℝ)).sqrt).const_mul
    (exp (T*b)*Fintype.card L)).const_mul C
  simp only [sqrt_zero,mul_zero,rootStep] at h₀
  have hz (a : ℝ) : Tendsto (fun n : ℕ => a / (n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop.const_div_atTop a).comp (tendsto_add_atTop_nat 1)
  filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),
    budget_large.eventually (h₀.eventually_lt_const h₄), size_large.eventually (small_eventually hT hb),
    size_large.eventually ((hz C).eventually_lt_const h₄),
    (ratio_zero (2*‖F‖)).eventually_lt_const h₄] with z hm h₁ hn h₂ h₃
  rcases z with ⟨m,n⟩
  dsimp only at *
  intro inst t ht
  let s := oldDensity n t
  have hs := old_pos ht.1 hn.1
  have hst : oldDensity n t ≤ T := (old_lt ht.1 n).le.trans ht.2
  have sm := hn.2.reduce (div_pos hs hn.1) (div_le_div_of_nonneg_right hst hn.1.le)
  have hc : C*(exp (s*b)*Fintype.card L*√((Fintype.card L:ℝ)/√m)) ≤ ε/4 := by
    apply le_trans _ h₁.le
    unfold s
    gcongr
  apply (h n sm (fun a i => (hw a i).2) m hm).trans
  rw [mul_add C,← mul_div_assoc,mul_one]
  unfold s at *
  linarith

end SBM
end Visibility
