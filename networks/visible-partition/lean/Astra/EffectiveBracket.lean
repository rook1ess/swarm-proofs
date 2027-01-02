module

public import Astra.SchemePrecision
public import Astra.ThresholdBracket

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

variable {M N : ℕ} [NeZero M]

def tolerance (L : Type) [Fintype L] (N : ℕ) := meshError L N/2

def budget (S : Sym L) (N : ℕ) :=
  ⌈errorConst S ((S.r^2)⁻¹) / tolerance L N⌉₊+1

instance budget_nonzero (S : Sym L) (N : ℕ) : NeZero (budget S N) := ⟨Nat.succ_ne_zero _⟩

def sample (S : Sym L) (N j : ℕ) :=
  approximation S (budget S N) (j*S.meshSize N)

theorem tol_pos (L : Type) [Fintype L] [Nonempty L] (hn : 0 < N) :
    0 < tolerance L N := by
  have := qpos L
  unfold tolerance meshError; positivity

theorem sample_error (S : Sym L) (hn : 2 ≤ N) (hj : j < N) :
    |sample S N j-S.F (j*S.meshSize N)| ≤ tolerance L N := by
  have hp : 0 < N := by omega
  have hs := S.mesh_pos hp
  have hu := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj.le) hs.le).trans_eq
    (S.mesh_length hp)
  rw [abs_sub_comm]
  apply (approximation_error S (budget S N) (by positivity) hu).trans
  have hh : 0 < (budget S N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [div_le_iff₀ hh,mul_comm]
  exact (div_le_iff₀ (tol_pos L hp)).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))

theorem close_enough (S : Sym L) (hn : 2 ≤ N) (z : ℕ → ℝ)
    (hz : ∀ j, 0 < j → j < N → |z j-sample S N j| ≤ tolerance L N) :
    S.WithinMesh N z := by
  intro i hi hj
  apply (abs_sub_le _ (sample S N i) _).trans
  exact (add_le_add (hz i hi hj) (sample_error S hn hj)).trans_eq (add_halves _)

theorem finite_bracket (S : Sym L) (hq : 5 ≤ Fintype.card L) (hn : 2 ≤ N) :
    S.threshold ∈ Set.Icc (S.bracketLo N (sample S N)) (S.bracketHi N (sample S N)) ∧
    S.bracketHi N (sample S N)-S.bracketLo N (sample S N) ≤ 2/(N*S.r^2) := by
  refine S.threshold_bracket _ hq hn (close_enough S hn _ ?_)
  intro i _ _
  rw [sub_self,abs_zero]
  exact (tol_pos L (by omega : 0 < N)).le

theorem rational_bracket (S : Sym L) (hq : 5 ≤ Fintype.card L) (hn : 2 ≤ N)
    (z : ℕ → ℚ) (hz : ∀ j, 0 < j → j < N → |(z j:ℝ)-sample S N j| ≤ tolerance L N) :
    let f := fun j => (z j:ℝ)
    S.threshold ∈ Set.Icc (S.bracketLo N f) (S.bracketHi N f) ∧
    S.bracketHi N f-S.bracketLo N f ≤ 2/(N*S.r^2) :=
  S.threshold_bracket _ hq hn (close_enough S hn _ hz)

end Astra.Scheme
