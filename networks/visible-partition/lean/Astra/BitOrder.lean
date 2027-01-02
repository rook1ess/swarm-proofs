module

public import Astra.LogLocal
public import Astra.StackOrder
public import Astra.GraphSignal

@[expose] public section
noncomputable section
namespace Astra.Binary
open FiniteLaw

variable {X : Type*} [Fintype X] {δ h : ℝ} {w : X → ℝ}

/-- A single bit, including the contribution of a missing edge. -/
def bit (s : Small δ h) (hw : ∀ x, w x ∈ Set.Ioc (0:ℝ) h) : Signal X Bool where
  base := coin δ
  lr x b := if b then w x else (1-δ*w x)/(1-δ)
  pos x b := by
    cases b
    · exact div_pos (by linarith [s.bound (hw x).2]) (sub_pos.mpr s.domain.2)
    · exact (hw x).1
  avg x := by
    rw [coin_mean ⟨s.domain.1.le,s.domain.2.le⟩]
    simp only [Bool.false_eq_true,↓reduceIte,mul_div_cancel₀ _ (sub_pos.mpr s.domain.2).ne']
    ring

theorem bit_cost (s : Small δ h) (hw : ∀ x, w x ∈ Set.Ioc (0:ℝ) h) (p : FiniteLaw X) :
    (bit s hw).cost p =
      δ*Λ (p.expect w) + (1-δ)*Λ ((1-δ*p.expect w)/(1-δ)) := by
  rw [Signal.cost_eq]
  change (coin δ).expect _ = _
  rw [coin_mean ⟨s.domain.1.le,s.domain.2.le⟩]
  simp [Signal.mix,bit,expect_div,expect_sub,expect_const,expect_mul_left]

theorem absent_cost (s : Small δ h) {z : ℝ} (hz : z ≤ h) :
    (1-δ)*Λ ((1-δ*z)/(1-δ)) ∈ Set.Icc 0 (2*δ^2*(z-1)^2) := by
  have hp := sub_pos.mpr s.domain.2
  have hv := div_pos (show 0 < 1-δ*z by linarith [s.bound hz]) hp
  refine ⟨mul_nonneg hp.le (Λ_nonneg hv),?_⟩
  apply (mul_le_mul_of_nonneg_left (Λ_upper hv) hp.le).trans
  rw [show (1-δ)*((1-δ*z)/(1-δ)-1)^2=δ^2*(z-1)^2/(1-δ) by field_simp;ring,
    div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right s.half (mul_nonneg (sq_nonneg δ) (sq_nonneg (z-1)))]

theorem bit_range (s : Small δ h) (hw : ∀ x, w x ∈ Set.Ioc (0:ℝ) h) (p : FiniteLaw X)
    {R : ℝ} (hf : δ ≤ R) (hb : |p.expect w-1| ≤ R) (hl : 1/2 ≤ p.expect w) :
    let z := δ*(p.expect w-1)^2
    (1-8*R)*z ≤ 2*(bit s hw).cost p ∧ 2*(bit s hw).cost p ≤ (1+8*R)*z := by
  have hv := Λ_third_order (x := p.expect w-1) (by linarith)
  rw [add_sub_cancel] at hv
  have ha := hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))
  have hh := absent_cost s ((p.expect_mono (fun x => (hw x).2)).trans_eq (p.expect_const h))
  have hz := mul_nonneg s.pos.le (sq_nonneg (p.expect w-1))
  have hu := mul_le_mul_of_nonneg_right hf hz
  have hp := mul_nonneg (s.pos.le.trans hf) hz
  rw [bit_cost]
  dsimp only
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ha).1 s.pos.le,hh.1,hp]
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ha).2 s.pos.le,hh.2,hu]

end Astra.Binary
