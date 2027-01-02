module

public import Astra.SchemeError

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

variable {M : ℕ} [NeZero M] {T : ℝ}

/-- One finite family, with the two grid sizes and the observation cutoff
    determined by a single integer. -/
def approximation (S : Sym L) (M : ℕ) [NeZero M] (t : ℝ) :=
  estimate S (directions (M := M) (H := denominator L M)) (M^2) M (steps (M^2) t)

omit [DecidableEq L] in
theorem coefficients (S : Sym L) (M : ℕ) [NeZero M] (ht : 0 ≤ t) (hT : t ≤ T) :
    S.markBound/(↑(M^2:ℕ):ℝ) +
      allowance S.markBound (netConst S/M) M (steps (M^2) t)/(↑(M^2:ℕ):ℝ) +
      (1+T)^2*Real.log S.upper/M ≤ errorConst S T/M := by
  let k := steps (M^2) t
  let B := S.markBound
  let A := netConst S
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hp := zero_lt_one.trans_le hm
  have hb : 0 < B := S.markBound_pos
  have ha : 0 < A := netConst_pos S
  have hk : (k:ℝ) ≤ T*(M:ℝ)^2 := by
    have he := (time_grid (M^2) ht).1.trans hT
    rw [clock,unitRate,← mul_div_assoc,mul_one,Nat.cast_pow,div_le_iff₀ (by positivity)] at he
    exact he
  have hv : 4*(B/M) ≤ 4*B :=
    mul_le_mul_of_nonneg_left (div_le_self hb.le hm) (by norm_num)
  have hl : B + ((M:ℝ)+2)*B + 4*(B/M) ≤ 8*B*M := by
    linarith only [hv,mul_le_mul_of_nonneg_right hm hb.le]
  have hu : (k:ℝ)*(2*(A/M)+6*(B/M)) ≤ T*(2*A+6*B)*M := by
    apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*(A/M)+6*(B/M))).trans_eq
    field_simp
  unfold allowance errorConst
  rw [Nat.cast_pow,← add_div,add_div (8*S.markBound+T*(2*netConst S+6*S.markBound))]
  apply add_le_add_left _ _
  rw [div_le_div_iff₀ (by positivity) hp]
  rw [sq (M:ℝ),← mul_assoc _ (M:ℝ) (M:ℝ)]
  apply mul_le_mul_of_nonneg_right _ hp.le
  unfold k B A at hu
  unfold B at hl
  linarith only [hl,hu]

theorem approximation_error (S : Sym L) (M : ℕ) [NeZero M] (ht : 0 ≤ t) (hT : t ≤ T) :
    |S.F t - approximation S M t| ≤ errorConst S T / M := by
  have hd := net_covers S M (denominator L M)
  rw [net_identity] at hd
  exact (finite_error hd (M^2) M M ht hT).trans (coefficients S M ht hT)

end Astra.Scheme
