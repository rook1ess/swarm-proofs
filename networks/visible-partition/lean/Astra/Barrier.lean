module

public import Astra.Ready

@[expose] public section
noncomputable section
namespace Astra.Comp

def penalty (B : ℝ) (m : ℕ) (j : ℕ) := (B+1)*((j:ℝ)-2*m)^2/m
def contactConst (B σ : ℝ) := (3*B+2)/σ + 1

variable {u v : ℕ → ℝ} {n m : ℕ} [NeZero n] [NeZero m] {B σ : ℝ}

theorem real_size (m : ℕ) [NeZero m] : (1:ℝ) ≤ m := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)

theorem penalty_nonneg (hB : 0 ≤ B) (m j : ℕ) : 0 ≤ penalty B m j := by
  unfold penalty; positivity

theorem penalty_zero (B : ℝ) : penalty B m 0 = 4*(B+1)*m := by
  have hm := zero_lt_one.trans_le (real_size m)
  unfold penalty; push_cast; field_simp; ring

theorem penalty_slope (B : ℝ) (m j : ℕ) :
    diffSeq (penalty B m) j = (B+1)*(2*j+1-4*m)/m := by
  simp only [diffSeq,penalty,Nat.cast_add,Nat.cast_one]; ring

theorem penalty_edge (hB : 0 ≤ B) :
    penalty B m 1 - penalty B m 0 ≤ -3*(B+1) := by
  have hm := zero_lt_one.trans_le (real_size m)
  have he := penalty_slope B m 0
  simp only [diffSeq,Nat.cast_zero,zero_add,mul_zero] at he
  rw [he,div_le_iff₀ hm]
  nlinarith [real_size m,mul_le_mul_of_nonneg_right (real_size m) hB]

theorem penalty_far (hB : 0 ≤ B) {j : ℕ} (hj : 6*m ≤ j) :
    penalty B m 0 + j*B ≤ penalty B m j := by
  have hm := zero_lt_one.trans_le (real_size m)
  have hj' : 6*(m:ℝ) ≤ j := by exact_mod_cast hj
  rw [penalty_zero,penalty,le_div_iff₀ hm]
  have h₁ := mul_le_mul_of_nonneg_right hj' (show 0 ≤ (j:ℝ) * (B+1) by positivity)
  linarith [mul_nonneg (show 0 ≤ (m:ℝ)*j by positivity) hB,show 0 ≤ (m:ℝ)*j by positivity]

def rival (m : ℕ) [NeZero m] (B : ℝ) (v : ℕ → ℝ) (j : ℕ) :=
  meanSeq m v j + penalty B m j

theorem rival_step (m : ℕ) [NeZero m] (B : ℝ) (v : ℕ → ℝ) (j : ℕ) :
    diffSeq (rival m B v) j =
      diffSeq (meanSeq m v) j + (B+1)*(2*j+1-4*m)/m := by
  rw [← penalty_slope]
  unfold rival diffSeq; ring

theorem rival_convex (hv : BoundedSteps v B) (hB : 0 ≤ B) :
    Steps (rival m B v) (diffSeq (rival m B v)) := by
  refine ⟨?_,fun _ => rfl⟩
  intro i j hij
  rw [rival_step,rival_step]
  exact add_le_add ((hv.smooth (m := m)).1.1 hij)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by gcongr) (by positivity)) (Nat.cast_nonneg _))

theorem rival_lip (hv : BoundedSteps v B) (hB : 0 ≤ B)
    (hs : 0 < σ) (hm : σ*n ≤ m) (i k : ℕ) :
    diffSeq (rival m B v) (i+k) - diffSeq (rival m B v) i ≤ k*(contactConst B σ/n) := by
  have hn := zero_lt_one.trans_le (real_size n)
  have hm' := zero_lt_one.trans_le (real_size m)
  have he : (3*B+2)/m ≤ contactConst B σ/n := by
    calc
      _ ≤ (3*B+2)/(σ*n) := by gcongr
      _ ≤ _ := by rw [← div_div,contactConst]; gcongr; linarith
  rw [rival_step,rival_step,Nat.cast_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k))
  have hh := hv.mean_lip (m := m) i k
  linarith [show (B+1)*(2*((i:ℝ)+k)+1-4*m)/m - (B+1)*(2*i+1-4*m)/m +
    k*(B/m) = k*((3*B+2)/m) by ring]

theorem rival_outside (hu : BoundedSteps u B) (hv : BoundedSteps v B)
    (hB : 0 ≤ B) {j : ℕ} (hj : 6*m ≤ j) :
    u j - rival m B v j ≤ u 0 - rival m B v 0 := by
  have h₁ := (hu.1.sandwich 0 j).2
  simp only [zero_add] at h₁
  have h₂ := (hv.smooth (m := m)).mono (Nat.zero_le j)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (hu.2 j).2 (Nat.cast_nonneg _))
  unfold rival
  linarith [penalty_far hB hj]

theorem rival_interior (hu : BoundedSteps u B) (hv : BoundedSteps v B) (hB : 0 ≤ B)
    {j : ℕ} (h : ∀ i, u i - rival m B v i ≤ u j - rival m B v j + (1:ℝ)/n) : 0 < j := by
  by_contra! hz
  have hh := h 1
  rw [Nat.eq_zero_of_le_zero hz] at hh
  unfold rival at hh
  have hs := (hv.smooth (m := m)).2 0
  have hd : (1:ℝ)/n ≤ 1 := unitRate_le n
  linarith [hs.2,(hu.2 0).1,penalty_edge (m := m) hB]

end Astra.Comp
