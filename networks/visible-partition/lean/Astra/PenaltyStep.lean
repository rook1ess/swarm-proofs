module

public import Astra.DiscreteMean

@[expose] public section
noncomputable section
namespace Astra.Scheme
variable {m : ℕ} {B : ℝ} {u g : ℕ → ℝ}

def price (m : ℕ) (B : ℝ) (j : ℕ) := B/m*((j:ℝ)-2)^2

theorem price_pos (hB : 0 ≤ B) (j : ℕ) : 0 ≤ price m B j := by
  unfold price; positivity

theorem price_bend (j : ℕ) (hj : 2 ≤ j) :
    2*(price m B (j+1)-price m B j)+(price m B (j-2)-price m B j) = 6*(B/m) := by
  unfold price
  rw [Nat.cast_sub hj,Nat.cast_succ,Nat.cast_ofNat]
  ring

theorem price_rise [NeZero m] (hB : 0 ≤ B) {j : ℕ} (hj : m+2 ≤ j) :
    B ≤ price m B (j+1)-price m B j := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hh : (m:ℝ)+2 ≤ j := by exact_mod_cast hj
  unfold price
  rw [Nat.cast_succ,← mul_sub,div_mul_eq_mul_div,le_div_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (by linarith) hB

theorem price_max (hu : BoundedSteps u B) (m : ℕ) [NeZero m] :
    ∃ j : ℕ, 2 ≤ j ∧ ∀ i, u i-price m B i ≤ u j-price m B j := by
  let A := Finset.Icc 2 (m+2)
  have hm : 0 ≤ B := (hu.2 0).1.trans (hu.2 0).2
  have ha : 2 ∈ A := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image A (fun i => u i-price m B i) ⟨_,ha⟩
  refine ⟨j,(Finset.mem_Icc.mp hj).1,?_⟩
  intro i
  have ht (k : ℕ) (hk : m+2 ≤ k) : u k-price m B k ≤ u j-price m B j := by
    induction k, hk using Nat.le_induction with
    | base => exact h _ (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
    | succ l hl ih => linarith only [ih,(hu.2 l).2,price_rise hm hl]
  rcases le_total i 2 with hi|hi
  · apply le_trans _ (h _ ha)
    have hz : price m B 2 = 0 := by simp [price]
    linarith only [hu.mono hi,hz,price_pos (m := m) hm i]
  rcases le_total i (m+2) with hl|hl
  · exact h _ (Finset.mem_Icc.mpr ⟨hi,hl⟩)
  exact ht i hl

theorem price_gap {j : ℕ} (hj : 2 ≤ j)
    (hl : ∀ i, g i ≤ diffSeq u i) (hh : ∀ i, diffSeq u i ≤ g (i+1))
    (he : ∀ i, u i-price m B i ≤ u j-price m B j) :
    g j-g (j-1) ≤ 6*(B/m) := by
  have hp := hl j
  have h₁ := hh (j-1)
  have h₂ := hh (j-2)
  rw [show j-2+1 = j-1 by omega] at h₂
  unfold diffSeq at hp h₁ h₂
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₁
  rw [show j-2+1 = j-1 by omega] at h₂
  linarith only [hp,h₁,h₂,he (j+1),he (j-2),price_bend (m := m) (B := B) j hj]

end Astra.Scheme
