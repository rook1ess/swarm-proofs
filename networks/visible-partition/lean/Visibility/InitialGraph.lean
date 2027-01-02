module
public import Visibility.HoldoutLaw

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
variable {L : Type*} {k n : ℕ} (h : k ≤ n)

def prefixGraph (g : Graph n) : Graph k := fun e =>
  g ⟨(Fin.castLE h e.val.1,Fin.castLE h e.val.2),e.property⟩

def prefixSample (z : Sample n L) : Sample k L := (z.1 ∘ Fin.castLE h,prefixGraph h z.2)

end Net

namespace SBM
open Holdout Net Real
variable {L : Type*} [Fintype L] (M : SBM L) {k n : ℕ} {t s b : ℝ}

theorem prefix_expect (h : k ≤ n) (hr : t/n = s/k) (F : Sample k L → ℝ) :
    (M.joint n t).expect (fun z => F (prefixSample h z)) = (M.joint k s).expect F := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have he := M.train_holdout hr (fun z _ => F z)
  simp only [expect_const] at he
  exact he

theorem prefix_prob (h : k ≤ n) (hr : t/n = s/k) (A : Graph k → Prop) :
    prob (M.law n t) (fun g => A (prefixGraph h g)) = prob (M.law k s) A := by
  rw [prob,prob,← M.marginal,← M.marginal]
  exact M.prefix_expect h hr (fun z => hit A z.2)

theorem prefix_control (h : k ≤ n) (D : ℕ) (hD : n ≤ k + D)
    (hk : 0 < (k:ℝ)) (hb : ∀ a i, M.kernel a i ≤ b) (hn : 2*b ≤ k)
    (A : Sample k L → Prop) :
    prob (M.joint n 1) (fun z => A (prefixSample h z)) ^ 2 ≤
      exp (2*(D:ℝ)^2*b) * prob (M.joint k 1) A := by
  have he : (k:ℝ) ≤ n := Nat.cast_le.mpr h
  have hp := hk.trans_le he
  have hs : 0 ≤ (k:ℝ)/n := (div_pos hk hp).le
  have hu : (k:ℝ)/n ≤ 1 := (div_le_one hp).mpr he
  have h₀ : 1/(n:ℝ) = ((k:ℝ)/n)/k := by field_simp
  have hm : (n:ℝ) ≤ k+D := by exact_mod_cast hD
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.cast_pos.mp hp)
  have hx : (k:ℝ) * ((k:ℝ)/n-1)^2 ≤ (D:ℝ)^2 := by
    rw [show (k:ℝ)/n-1 = ((k:ℝ)-n)/n by rw [sub_div,div_self hp.ne'],div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have ha : ((k:ℝ)-n)^2 ≤ (D:ℝ)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
    rw [mul_comm ((D:ℝ)^2)]
    exact mul_le_mul (he.trans (by nlinarith)) ha (sq_nonneg _) (sq_nonneg _)
  have h₂ : (k:ℝ)/n*b ≤ k := by
    by_cases h' : 0 ≤ b
    · exact (mul_le_of_le_one_left h' hu).trans (by linarith)
    · exact (mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_ge h')).trans hk.le
  have hc := M.toModel.local_controls hk zero_lt_one hs hb (by linarith) h₂ hx
  rw [div_one] at hc
  change (M.joint n 1).expect (fun z => hit A (prefixSample h z)) ^ 2 ≤ _
  rw [M.prefix_expect h h₀ (hit A)]
  exact hc _ (hit_mem A)

end SBM
end Visibility
