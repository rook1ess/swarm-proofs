module
public import Visibility.TemplateErrors
public import Visibility.SlopeError

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
variable {H : ℕ}

theorem template_fit (hH : 0 < H) :
    ∀ᶠ m : ℕ in atTop, ∀ {j : ℕ} {A : Tables} {T : Template j}, T.Good A m H →
    Within (T.position H) T.group (radius H) →
    Fits (T.model.quotient T.group) 1 (inferParams j A m) m (countError H + rateError H) := by
  filter_upwards [eventually_ge_atTop H, (step_zero (errorSize H)).eventually
    (gt_mem_nhds (tolerance_pos H (show (0:ℝ) < 1/H by positivity) (radius_pos hH)))]
    with m hm hε j A T ht hc
  obtain ⟨U,hu,he⟩ := infer_good ht
  obtain ⟨e,he'⟩ := match_good ht hu hc hm hε
  rw [he]
  refine ⟨e,countError H/Real.sqrt m,rateError H/Real.sqrt m,
    div_nonneg (countError_nonneg hH) (Real.sqrt_nonneg _),
    div_nonneg (rateError_nonneg hH) (Real.sqrt_nonneg _),?_,?_,?_⟩
  · have hm' := hH.trans_le hm
    rw [← add_div,mul_div_cancel₀ _ (by positivity : Real.sqrt m ≠ 0)]
  · intro c
    rw [abs_sub_comm]
    exact prop_error ht hu hm he' c
  · intro c b
    rw [one_mul]
    exact rate_error ht hu hm he' c b

end RecoveryFit

theorem Fits.resize {C : Type*} [Fintype C] {Q : SBM C} {t ε : ℝ} {y : Estimate}
    {m n k : ℕ} (h : Fits Q t y m ε) (hn : n ≤ k*m) :
    Fits Q t y n (Real.sqrt k * ε) := by
  obtain ⟨e,r,s,hr,hs,he,hp,hb⟩ := h
  refine ⟨e,r,s,hr,hs,?_,hp,hb⟩
  have hl := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hn)
  rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg k)] at hl
  apply (mul_le_mul_of_nonneg_right hl (add_nonneg hr hs)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)

end Visibility
