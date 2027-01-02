module
public import Visibility.RatePrior

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Sequences that are negligible against a positive reference sequence. -/
namespace Inside

/-- `f` is eventually a small multiple of `A`. -/
def Negl (A f : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |f i| ≤ ε*A i

variable {A f g : ℕ → ℝ}

theorem Negl.add (hf : Negl A f) (hg : Negl A g) : Negl A fun i => f i+g i := by
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε),hg (ε/2) (half_pos hε)] with i h₁ h₂
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem Negl.neg (hf : Negl A f) : Negl A fun i => -f i := by
  intro ε hε
  filter_upwards [hf ε hε] with i h
  rwa [abs_neg]

theorem Negl.sub (hf : Negl A f) (hg : Negl A g) : Negl A fun i => f i-g i := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Negl.bound {B : ℝ} (hB : 0 ≤ B) (hg : Negl A g) (h : ∀ᶠ i in atTop, |f i| ≤ B*|g i|) :
    Negl A f := by
  intro ε hε
  filter_upwards [hg (ε/(B+1)) (by positivity),h] with i h₁ h₂
  have hp : 0 ≤ ε/(B+1)*A i := (abs_nonneg _).trans h₁
  calc
    |f i| ≤ B*(ε/(B+1)*A i) := h₂.trans (mul_le_mul_of_nonneg_left h₁ hB)
    _ ≤ (B+1)*(ε/(B+1)*A i) := mul_le_mul_of_nonneg_right (by linarith) hp
    _ = _ := by
      field_simp

theorem Negl.scale (B : ℝ) (hg : Negl A g) : Negl A fun i => B*g i :=
  hg.bound (abs_nonneg B) (Eventually.of_forall fun _ => (abs_mul _ _).le)

theorem Negl.times {u : ℕ → ℝ} {B : ℝ} (hg : Negl A g) (hu : ∀ i, |u i| ≤ B) :
    Negl A fun i => u i*g i :=
  hg.bound ((abs_nonneg _).trans (hu 0)) (Eventually.of_forall fun i => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _))

theorem Negl.zero (hA : ∀ i, 0 ≤ A i) : Negl A fun _ => 0 := fun ε hε =>
  Eventually.of_forall fun i => by
    rw [abs_zero]
    exact mul_nonneg hε.le (hA i)

theorem Negl.sum {I : Type*} (hA : ∀ i, 0 ≤ A i) (S : Finset I) {F : I → ℕ → ℝ}
    (h : ∀ j ∈ S, Negl A (F j)) : Negl A fun i => ∑ j ∈ S, F j i := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Negl.zero hA
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- It suffices to bound `f` up to an arbitrarily small multiple of the reference. -/
theorem Negl.close (h : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℝ, Negl A g ∧
    ∀ᶠ i in atTop, |f i| ≤ ε*A i+|g i|) : Negl A f := by
  intro ε hε
  obtain ⟨g,hg,hh⟩ := h (ε/2) (half_pos hε)
  filter_upwards [hh,hg (ε/2) (half_pos hε)] with i h₁ h₂
  linarith

/-- A positive reference is not negligible. -/
theorem Negl.false (hA : ∀ i, 0 < A i) (h : Negl A A) : False := by
  obtain ⟨i,hi⟩ := (h (1/2) (by norm_num)).exists
  rw [abs_of_pos (hA i)] at hi
  linarith [hA i]

end Inside
end Visibility
