module

public import Astra.WidthFees

@[expose] public section
noncomputable section
namespace Astra.Width
open Grid FiniteLaw

def factor (B C D : ℝ) :=
  1+billFactor D (rawFee B C)+2*billFactor D (smoothFee B C)

/-- The two finite-size errors cannot pay for an interior maximum with a large
    enough time and width penalty. All functions are in units of one mark. -/
theorem exclusion {B C D : ℝ} (hB : 0 ≤ B) (hC : 0 < C) (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 < L ∧
    ∀ {m j : ℕ} [NeZero m] {u v f g p : ℕ → ℝ} {R K w : ℝ},
    L ≤ K → 1 ≤ R → R ≤ j → j ≤ m → w ∈ Set.Ioc (0:ℝ) 1 →
    Shape u f B → Shape v g B → Touch m j u v p R K C →
    K/R ≤ C*w^8 → K*slope R j ≤ C*(w^4+j/R^2) → scatter g m j ≤ (C*w^4)^2 →
    (∀ k : ℕ, 0 < k → 100*k ≤ j →
      w^8 ≤ 1/R+cost R D k f (2*j)+2*av m (fun z => cost R D k g (index m j z))) →
    False := by
  let F := factor B C D
  have hf : 0 < F := by
    have hp := billFactor_pos hD (rawFee_pos hB hC).le
    have hq := billFactor_pos hD (smoothFee_pos hB hC).le
    unfold F factor; positivity
  let r := min (1/100) (1/(2*F))
  have hr : r ∈ Set.Ioc (0:ℝ) (1/100) := ⟨by unfold r; positivity,min_le_left _ _⟩
  have hh : 2*F*r ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hp := hr.1
  let d := r^4
  have hd : d ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨by unfold d; positivity,pow_le_one₀ hp.le (by linarith [hr.2])⟩
  have ht := hd.1
  let L := 36*C/d^2
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L,hl,?_⟩
  intro m j _ u v f g p R K w hK hR hj hm hw hu hv hc ha hb hs he
  have hz := hl.trans_le hK
  have hq := zero_lt_one.trans_le hR
  have hg : 36*C ≤ K*d^2 := (div_le_iff₀ (sq_pos_of_pos ht)).mp hK
  have ha' : 1 ≤ d^2*w^8*R := by
    apply le_of_mul_le_mul_left _ hC
    have hi := mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp ha) (sq_nonneg d)
    linarith only [hg,hi,hC]
  have hb' : 18*slope R j ≤ d^2/2*(w^4+j/R^2) := by
    apply le_of_mul_le_mul_left _ hz
    have hi := mul_le_mul_of_nonneg_right hg (show 0 ≤ w^4+j/R^2 by positivity)
    linarith only [hb,hi]
  obtain ⟨k,h⟩ := choose_stride (scale_of_forcing hR hj hd hw ha' hb') hr
  have h₁ := h.raw_bill hm hC hD hu hv hs hc hz.le hb
  have h₂ := h.smooth_bill hm hC hD hs hv.toCurve
  have h₃ : 1/R ≤ r*w^8 := h.inv_root.trans
    (mul_le_mul_of_nonneg_right (h.rpow_le (by decide)) (by positivity))
  have hi := he k h.positive h.range
  have hw' := pow_pos hw.1 8
  have hm' := mul_le_mul_of_nonneg_right hh hw'.le
  unfold F factor at hm'
  linarith only [h₁,h₂,h₃,hi,hw',hm']

end Astra.Width
