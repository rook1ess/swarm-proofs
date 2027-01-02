module

public import Astra.SchemeStability
public import Astra.TableBound

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

def steps (n : ℕ) (t : ℝ) := ⌊t*n⌋₊

theorem time_grid (n : ℕ) [NeZero n] (ht : 0 ≤ t) :
    clock n (steps n t) ≤ t ∧ t-clock n (steps n t) ≤ 1/(n:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [clock,unitRate,← mul_div_assoc,mul_one]
  constructor
  · rw [div_le_iff₀ hn]; exact Nat.floor_le (by positivity)
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hn]
  exact (Nat.lt_floor_add_one _).le.trans_eq (add_comm _ _)

theorem time_error (S : Sym L) (n : ℕ) [NeZero n] (ht : 0 ≤ t) :
    |S.F t-S.F (clock n (steps n t))| ≤ S.markBound/n := by
  obtain ⟨hl,hu⟩ := time_grid n ht
  have he := S.free_lip blank ht (clock_pos n (steps n t))
  rw [S.free_empty ht,S.free_empty (clock_pos _ _),abs_of_nonneg (sub_nonneg.mpr hl)] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hu S.markBound_pos.le).trans_eq (by ring))

theorem finite_error (hd : Covers S d ε) (n m J : ℕ) [NeZero n] [NeZero m] [NeZero J]
    {T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    |S.F t - estimate S d n J (steps n t)| ≤ S.markBound/n +
      allowance S.markBound ε m (steps n t)/n + (1+T)^2*Real.log S.upper/J := by
  let k := steps n t
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hi : |S.F (clock n k)-play S d n k blank/n| ≤ allowance S.markBound ε m k/n := by
    rw [abs_sub_comm,← mul_div_cancel_left₀ (S.F (clock n k)) hn.ne',← sub_div,abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (play_bound hd n m k) hn.le
  apply (abs_sub_le _ (play S d n k blank/n) _).trans
  apply add_le_add _ (estimate_close S d n J ((time_grid n ht).1.trans hT))
  exact (abs_sub_le _ (S.F (clock n k)) _).trans (add_le_add (time_error S n ht) hi)

def errorConst (S : Sym L) (T : ℝ) :=
  8*S.markBound + T*(2*netConst S+6*S.markBound) + (1+T)^2*Real.log S.upper

omit [DecidableEq L] in
theorem netConst_pos (S : Sym L) : 0 < netConst S := by
  have := S.markBound_pos
  have := modulus_pos S
  have := qpos L
  unfold netConst
  positivity

omit [DecidableEq L] in
theorem errorConst_pos (S : Sym L) {T : ℝ} (ht : 0 ≤ T) : 0 < errorConst S T := by
  have := S.markBound_pos
  have := netConst_pos S
  have := Real.log_nonneg S.upper_ge
  unfold errorConst
  positivity

end Astra.Scheme
