module
public import Visibility.SideZero

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Astra.Binary Real Pin
namespace Side
variable {η b x : ℝ}

theorem coin_positive {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (y : Bool) :
    0 < (coin p).weight y := by
  cases y
  · simpa [coin,clip_eq hp.1.le hp.2.le] using sub_pos.mpr hp.2
  · simpa [coin,clip_eq hp.1.le hp.2.le] using hp.1

theorem valid_bit (sm : Small η b) (hx : 0 < x) (hu : x ≤ b) :
    η*x ∈ Set.Ioo (0:ℝ) 1 := ⟨mul_pos sm.pos hx,(sm.bound hu).trans_lt (by norm_num)⟩

theorem bit_cost (sm : Small η b) (hx : 0 < x) (hu : x ≤ b) :
    KL (coin (η*x)) (coin η) - η*Λ x ∈ Set.Icc (0:ℝ) (2*η^2*(b+1)^2) := by
  have hv := valid_bit sm hx hu
  have hp := sm.pos
  have h₁ := sub_pos.mpr sm.domain.2
  have h₂ := sub_pos.mpr hv.2
  have he : KL (coin (η*x)) (coin η) - η*Λ x =
      (1-η)*Λ ((1-η*x)/(1-η)) := by
    rw [KL,coin_mean (Set.Ioo_subset_Icc_self hv)]
    simp only [coin,clip_eq hv.1.le hv.2.le,clip_eq sm.pos.le sm.domain.2.le,↓reduceIte,
      Bool.false_eq_true,mul_div_cancel_left₀ _ hp.ne',Λ]
    field_simp
    ring
  rw [he]
  have hr := div_pos h₂ h₁
  refine ⟨mul_nonneg h₁.le (Λ_nonneg hr),?_⟩
  apply (mul_le_mul_of_nonneg_left (Λ_upper hr) h₁.le).trans
  have hu' : (x-1)^2 ≤ (b+1)^2 := sq_le_sq.mpr ((abs_le.mpr ⟨by linarith,by linarith⟩).trans
    (le_abs_self _))
  calc
    _ = η^2*(x-1)^2/(1-η) := by field_simp;ring
    _ ≤ η^2*(b+1)^2/(1/2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu' (sq_nonneg _))
        (by norm_num) (by linarith [sm.half])
    _ = _ := by ring

variable {L : Type*} [Fintype L] (M : SBM L) (sm : Small η b)
  (hu : ∀ a i, M.kernel a i ≤ b)

def bit (v : Msg L) : Side L Bool where
  kernel a := coin (η*M.field a v)
  base := coin η
  positive a := coin_positive (valid_bit sm (M.field_pos a v) (M.field_upper hu a v))
  full := coin_positive sm.domain

include sm hu in
theorem bit_prob (u v : Msg L) :
    (bit M sm hu v).prob u = coin (η*M.link u v) := by
  have hl : M.link u v ≤ b := by
    calc
      _ ≤ ∑ a, u.val a * b := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (M.field_upper hu a v) (u.property.1 a)
      _ = b := by rw [← Finset.sum_mul,u.property.2,one_mul]
  have hv := valid_bit sm (M.link_pos u v) hl
  have h (a) := valid_bit sm (M.field_pos a v) (M.field_upper hu a v)
  apply weights_ext
  intro y
  have he : (∑ a, η*M.field a v * u.val a) = η*M.link u v := by
    rw [SBM.link,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  cases y <;> simp only [prob,weight,linearTest,bit,coin,clip_eq hv.1.le hv.2.le,
    clip_eq (h _).1.le (h _).2.le,Bool.false_eq_true,↓reduceIte,sub_mul,one_mul,
    Finset.sum_sub_distrib,u.property.2,he]

end Side
end Visibility
