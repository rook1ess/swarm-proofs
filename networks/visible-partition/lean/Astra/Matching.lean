module

public import Astra.Permutation

@[expose] public section
noncomputable section
namespace Astra
open Equiv FiniteLaw

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq L] [Nonempty L]
variable (m : FiniteLaw V) (x y : V → L)

/-- Correct fraction under an explicit renaming of the second labeling. -/
def agreement (π : Perm L) := m.expect (fun i => if x i = π (y i) then (1 : ℝ) else 0)
def score (π : Perm L) := m.expect (fun i => C (x i) (π (y i)))

def bestPerm : Perm L :=
  (Finset.exists_max_image Finset.univ (agreement m x y) Finset.univ_nonempty).choose

def accuracy := agreement m x y (bestPerm m x y)
def gain := score m x y (bestPerm m x y)

omit [Nonempty L] in
theorem agreement_le (π : Perm L) : agreement m x y π ≤ accuracy m x y :=
  (Finset.exists_max_image Finset.univ (agreement m x y) Finset.univ_nonempty).choose_spec.2
    π (Finset.mem_univ _)

omit [Nonempty L] in
theorem score_eq (π : Perm L) : score m x y π = qreal L * agreement m x y π - 1 := by
  unfold score agreement
  rw [← expect_mul_left, ← m.expect_const 1, ← expect_sub]
  apply expect_congr
  intro i
  simp [C, mul_ite]

omit [Nonempty L] in
theorem gain_eq : gain m x y = qreal L * accuracy m x y - 1 := score_eq m x y _

theorem score_le (π : Perm L) : score m x y π ≤ gain m x y := by
  rw [score_eq, gain_eq]
  gcongr
  · exact (qpos L).le
  · exact agreement_le m x y π

theorem mean_score : (uniform (Perm L)).expect (score m x y) = 0 := by
  unfold score
  rw [swap_expect (uniform (Perm L)) m (fun π i => C (x i) (π (y i)))]
  simp only [perm_C, expect_const]

theorem gain_nonneg : 0 ≤ gain m x y := by
  have h := (uniform (Perm L)).expect_mono (score_le m x y)
  rwa [mean_score, expect_const] at h

theorem accuracy_min : 1 / qreal L ≤ accuracy m x y := by
  rw [div_le_iff₀ (qpos L)]
  have h := gain_nonneg m x y
  rw [gain_eq] at h
  nlinarith

omit [Nonempty L] in
theorem accuracy_max : accuracy m x y ≤ 1 := by
  unfold accuracy agreement
  exact (m.expect_mono (g := fun _ => 1) (fun i => by split <;> norm_num)).trans_eq
    (m.expect_const 1)

/-- Ordered vertex pairs, including the diagonal. -/
def overlap := m.expect (fun i => m.expect (fun j => C (x i) (x j) * C (y i) (y j)))

omit [Nonempty L] in
theorem score_sq (π : Perm L) :
    score m x y π ^ 2 =
      m.expect (fun i => m.expect (fun j => C (x i) (π (y i)) * C (x j) (π (y j)))) := by
  simp only [score, expect_mul_left, expect_mul_right, sq]

/-- Exact identity turning label-invariant overlap into a second moment over permutations. -/
theorem overlap_eq :
    overlap m x y = (qreal L - 1) * (uniform (Perm L)).expect (fun π => score m x y π ^ 2) := by
  let f := fun (π : Perm L) i j => C (x i) (π (y i)) * C (x j) (π (y j))
  simp only [score_sq]
  rw [swap_expect _ _ (fun π i => m.expect (f π i)), ← expect_mul_left]
  apply m.expect_congr
  intro i
  rw [swap_expect _ _ (fun π j => f π i j), ← expect_mul_left]
  exact m.expect_congr fun j => (perm_pair (x i) (x j) (y i) (y j)).symm

theorem mean_score_sq_le_gain :
    (uniform (Perm L)).expect (fun π => score m x y π ^ 2) ≤ gain m x y := by
  let p := uniform (Perm L)
  have ht (π : Perm L) : -1 ≤ score m x y π :=
    (m.expect_const (-1)).symm.trans_le (m.expect_mono fun i => C_min _ _)
  have h := p.expect_mono (f := fun π => score m x y π ^ 2)
    (g := fun π => (gain m x y - 1) * score m x y π + gain m x y)
    (fun π => by
      have h1 := ht π
      have h2 := score_le m x y π
      nlinarith)
  simpa only [p, expect_add, expect_mul_left, mean_score, mul_zero, expect_const, zero_add] using h

omit [Nonempty L] in
theorem gain_sq_le_mean_score_sq :
    gain m x y ^ 2 ≤ qreal (Perm L) *
      (uniform (Perm L)).expect (fun π => score m x y π ^ 2) := by
  rw [expect_uniform, qreal, mul_div_cancel₀ _ (by positivity : (Fintype.card (Perm L) : ℝ) ≠ 0)]
  exact Finset.single_le_sum (f := fun π => score m x y π ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (bestPerm m x y))

end Astra
