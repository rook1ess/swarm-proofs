module

public import Astra.GridSpan

@[expose] public section
noncomputable section
namespace Astra.Grid

structure Shape (v g : ℕ → ℝ) (B : ℝ) extends Curve g B where
  low : ∀ i, g i ≤ diffSeq v i
  high : ∀ i, diffSeq v i ≤ g (i+1)

def interp (v : ℕ → ℝ) (x : ℝ) :=
  v ⌊x⌋₊ + (x-⌊x⌋₊)*diffSeq v ⌊x⌋₊

variable {v g : ℕ → ℝ} {B : ℝ} {x y : ℝ}

theorem interp_eq (v : ℕ → ℝ) (x : ℝ) :
    interp v x = (1-(x-⌊x⌋₊))*v ⌊x⌋₊+(x-⌊x⌋₊)*v (⌊x⌋₊+1) := by
  unfold interp diffSeq; ring

theorem interp_nat (v : ℕ → ℝ) (i : ℕ) : interp v i = v i := by
  simp [interp]

namespace Shape
variable (h : Shape v g B)
include h

theorem steps : Steps v (diffSeq v) :=
  ⟨monotone_nat_of_le_succ fun i => (h.high i).trans (h.low _),fun _ => rfl⟩

theorem bounded : BoundedSteps v B :=
  ⟨h.steps,fun i => ⟨(h.bounds i).1.trans (h.low _),(h.high i).trans (h.bounds _).2⟩⟩

theorem rise (i j : ℕ) (hij : i ≤ j) :
    ((j:ℝ)-i)*g i ≤ v j-v i ∧ v j-v i ≤ ((j:ℝ)-i)*g j := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hl := (h.mono hj).trans (h.low j)
    have hu := h.high j
    have hx := mul_le_mul_of_nonneg_left (h.mono (Nat.le_succ j))
      (sub_nonneg.mpr (by exact_mod_cast hj : (i:ℝ) ≤ j))
    unfold diffSeq at hl hu
    rw [Nat.cast_succ]
    constructor <;> linarith only [hl,hu,ih.1,ih.2,hx]

theorem support_one (i j : ℕ) {a : ℝ} (ha : g i ≤ a) (hb : a ≤ diffSeq v i) :
    v i+((j:ℝ)-i)*a ≤ v j := by
  rcases le_total j i with he|he
  · have hp := mul_le_mul_of_nonneg_left ha
      (sub_nonneg.mpr (by exact_mod_cast he : (j:ℝ) ≤ i))
    linarith only [hp,(h.rise _ _ he).2]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [Nat.cast_add,add_sub_cancel_left]
  linarith only [(h.steps.sandwich i k).1,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k)]

theorem support_at (i : ℕ) {a : ℝ} (ha : g i ≤ a) (hb : a ≤ diffSeq v i) (hx : 0 ≤ x) :
    v i+(x-i)*a ≤ interp v x := by
  have hl := h.support_one i ⌊x⌋₊ ha hb
  have hu := h.support_one i (⌊x⌋₊+1) ha hb
  rw [Nat.cast_succ] at hu
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-(x-⌊x⌋₊) by
    linarith [Nat.lt_floor_add_one x])
  have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (Nat.floor_le hx))
  rw [interp_eq]
  linarith only [h₁,h₂]

theorem support (i : ℕ) (hx : 0 ≤ x) :
    v i+(x-i)*g i ≤ interp v x := h.support_at i le_rfl (h.low _) hx

theorem tilt (hx : 0 ≤ x) (y : ℝ) :
    interp v y-interp v x ≤ (y-x)*diffSeq v ⌊y⌋₊ := by
  have he := h.support_at ⌊y⌋₊ (h.low _) le_rfl hx
  rw [interp]
  linarith only [he]

theorem two_sided {j k : ℕ} (hk : k ≤ j) :
    k*span g k j ≤ v (j+k+k)-v j+(v (j-k-k)-v j) := by
  by_cases h' : k ≤ j-k
  · have h₁ := (h.rise j (j+k) (by omega)).1
    have h₂ := (h.rise (j+k) (j+k+k) (by omega)).1
    have h₃ := (h.rise (j-k) j (by omega)).2
    have h₄ := (h.rise (j-k-k) (j-k) (by omega)).2
    rw [Nat.cast_add] at h₁
    rw [Nat.cast_add] at h₂
    rw [Nat.cast_sub hk] at h₃
    rw [Nat.cast_sub h'] at h₄
    unfold span
    linarith only [h₁,h₂,h₃,h₄]
  · have h₁ := (h.rise j (j+k) (by omega)).1
    have h₂ := (h.rise (j+k) (j+k+k) (by omega)).1
    have h₃ := (h.rise (j-k) j (by omega)).2
    have h₄ := (h.rise 0 (j-k) (by omega)).2
    have h₅ := mul_le_mul_of_nonneg_right (show ((j-k:ℕ):ℝ) ≤ k by exact_mod_cast le_of_not_ge h')
      (h.bounds (j-k)).1
    rw [Nat.cast_add] at h₁
    rw [Nat.cast_add] at h₂
    rw [Nat.cast_sub hk] at h₃
    rw [Nat.cast_zero] at h₄
    rw [show j-k-k=0 by omega,span]
    linarith only [h₁,h₂,h₃,h₄,h₅]

end Shape
end Astra.Grid
