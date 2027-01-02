module

public import Astra.NumericSlope

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Equiv

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

def meshError (L : Type*) [Fintype L] (N : ℕ) := 1/(256*qreal L^3*N^3)
def meshHit (L : Type*) [Fintype L] (N : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  j = N ∨ (0 < j ∧ j < N ∧ meshError L N < f j)

open Classical in
def firstHit (L : Type*) [Fintype L] (N : ℕ) (f : ℕ → ℝ) :=
  Nat.find (show ∃ j, meshHit L N f j from ⟨N,Or.inl rfl⟩)

namespace Sym
variable (S : Sym L) {N j : ℕ}

def meshSize (N : ℕ) := 1/((N:ℝ)*S.r^2)

omit [DecidableEq L] [Nontrivial L] in
theorem mesh_pos (hN : 0 < N) : 0 < S.meshSize N := by
  have := S.hr.1
  unfold meshSize; positivity

omit [DecidableEq L] [Nontrivial L] in
theorem mesh_length (hN : 0 < N) : N*S.meshSize N = (S.r^2)⁻¹ := by
  have := S.hr.1
  unfold meshSize
  field_simp

omit [DecidableEq L] [Nontrivial L] in
theorem mesh_norm (hN : 0 < N) : S.r^2*S.meshSize N = 1/(N:ℝ) := by
  have := S.hr.1
  unfold meshSize
  field_simp

theorem mesh_forcing (hq : 5 ≤ Fintype.card L) (hj : j < N)
    (ht : S.threshold+S.meshSize N ≤ j*S.meshSize N) :
    4*meshError L N ≤ S.F (j*S.meshSize N) := by
  have hn := (Nat.zero_le j).trans_lt hj
  have hs := S.mesh_pos hn
  have hv := S.numeric_growth hq ((le_add_of_nonneg_right hs.le).trans ht)
  have hr := sq_pos_of_pos S.hr.1
  have hh : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
  have ha : (1:ℝ)/N ≤ 1-S.threshold*S.r^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hh hs.le
    rw [S.mesh_length hn,add_mul,one_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hs.le).trans h₁) hr.le
    rw [inv_mul_cancel₀ hr.ne'] at h₂
    have h₃ := mul_le_mul_of_nonneg_right ht hr.le
    linarith only [h₂,h₃,S.mesh_norm hn,mul_pos hs hr]
  have hb := mul_le_mul (pow_le_pow_left₀ (by positivity) ha 2)
    (show S.meshSize N ≤ j*S.meshSize N-S.threshold by linarith) hs.le (sq_nonneg _)
  have hc := mul_le_mul_of_nonneg_left hb hr.le
  have hd : ((1:ℝ)/N)^3 ≤ 64*qreal L^3*S.F (j*S.meshSize N) := by
    have he := congrArg (fun r => ((1:ℝ)/N)^2*r) (S.mesh_norm hn)
    linarith only [hc,he,hv]
  apply le_of_mul_le_mul_left _ (show 0 < 64*qreal L^3 by have := qpos L;positivity)
  apply le_trans _ hd
  have := qpos L
  unfold meshError
  exact le_of_eq (by field_simp;ring)

end Sym
end Astra
